#!/usr/bin/env python3
"""Static scanner for unreferenced Lean definitions and sibling/duplicate declarations.

Scans Lean 4 source trees (e.g., `_local/statements_only`, `TensorSieve`, `AlpogeToy`,
or external formalization archives) without modifying any source files. Reports:
  1. Definitions never referenced by any theorem/lemma in the same file.
  2. Sibling/twin definition pairs sharing a normalized stem (`another copy` risk).
  3. `sorry` and `axiom` counts per file.
"""
from __future__ import annotations

import argparse
import difflib
import json
import re
from dataclasses import asdict, dataclass
from pathlib import Path

DECL_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
    r"(def|abbrev|theorem|lemma|structure|inductive|axiom)\s+([A-Za-z0-9_'.]+)",
    re.MULTILINE,
)
BLOCK_COMMENT_RE = re.compile(r"/-.*?-/", re.DOTALL)
LINE_COMMENT_RE = re.compile(r"--[^\n]*")


@dataclass
class FileAudit:
    file: str
    defs: list[str]
    theorems: list[str]
    axioms: list[str]
    sorry_count: int
    unreferenced_defs: list[str]
    sibling_pairs: list[tuple[str, str, float]]


def strip_comments(text: str) -> str:
    text = BLOCK_COMMENT_RE.sub("", text)
    return LINE_COMMENT_RE.sub("", text)


def short_name(name: str) -> str:
    return name.split(".")[-1]


def stem_tokens(name: str) -> set[str]:
    base = short_name(name)
    parts = re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?=[A-Z]|$)|[0-9]+", base)
    return {p.lower() for p in parts if len(p) > 1}


def audit_file(path: Path, root: Path, similarity_threshold: float) -> FileAudit:
    raw = path.read_text(encoding="utf-8", errors="replace")
    clean = strip_comments(raw)

    decls: list[tuple[str, str, int]] = [
        (m.group(1), m.group(2), m.start()) for m in DECL_RE.finditer(clean)
    ]
    defs: list[str] = []
    theorems: list[str] = []
    axioms: list[str] = []

    theorem_bodies: list[str] = []
    for idx, (kind, name, start) in enumerate(decls):
        end = decls[idx + 1][2] if idx + 1 < len(decls) else len(clean)
        body = clean[start:end]
        if kind in ("def", "abbrev"):
            defs.append(name)
        elif kind in ("theorem", "lemma"):
            theorems.append(name)
            theorem_bodies.append(body)
        elif kind == "axiom":
            axioms.append(name)

    combined_theorems = "\n".join(theorem_bodies)
    unreferenced: list[str] = []
    for d in defs:
        s = short_name(d)
        if not re.search(rf"\b{re.escape(s)}\b", combined_theorems):
            unreferenced.append(d)

    siblings: list[tuple[str, str, float]] = []
    for i in range(len(defs)):
        for j in range(i + 1, len(defs)):
            a, b = defs[i], defs[j]
            sa, sb = short_name(a), short_name(b)
            if sa == sb:
                siblings.append((a, b, 1.0))
                continue
            ratio = difflib.SequenceMatcher(None, sa.lower(), sb.lower()).ratio()
            ta, tb = stem_tokens(a), stem_tokens(b)
            shared = len(ta & tb)
            if ratio >= similarity_threshold or (shared >= 2 and ratio >= 0.55):
                siblings.append((a, b, round(ratio, 3)))

    sorry_count = len(re.findall(r"\bsorry\b", clean))
    rel = str(path.relative_to(root)) if path.is_relative_to(root) else str(path)
    return FileAudit(
        file=rel,
        defs=defs,
        theorems=theorems,
        axioms=axioms,
        sorry_count=sorry_count,
        unreferenced_defs=unreferenced,
        sibling_pairs=siblings,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit Lean files for unreferenced defs and twin copies")
    parser.add_argument(
        "target",
        nargs="?",
        type=Path,
        default=Path(__file__).resolve().parent.parent / "_local" / "statements_only",
        help="Directory or single .lean file to audit",
    )
    parser.add_argument("--threshold", type=float, default=0.72, help="Name similarity threshold")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    args = parser.parse_args()

    target = args.target.resolve()
    if target.is_file():
        files = [target]
        root = target.parent
    else:
        files = sorted(target.rglob("*.lean"))
        root = target

    results = [audit_file(f, root, args.threshold) for f in files]
    if args.json:
        print(json.dumps([asdict(r) for r in results], indent=2))
        return

    total_defs = sum(len(r.defs) for r in results)
    total_thms = sum(len(r.theorems) for r in results)
    total_unref = sum(len(r.unreferenced_defs) for r in results)
    total_sibs = sum(len(r.sibling_pairs) for r in results)
    total_sorries = sum(r.sorry_count for r in results)

    print(f"Audited {len(results)} Lean files under {target}")
    print(
        f"Totals: {total_defs} defs, {total_thms} theorems/lemmas, "
        f"{total_unref} theorem-unreferenced defs, {total_sibs} sibling pairs, {total_sorries} sorry"
    )
    print("-" * 80)
    for r in results:
        if r.unreferenced_defs or r.sibling_pairs or r.axioms:
            print(f"{r.file}: defs={len(r.defs)} thms={len(r.theorems)} sorry={r.sorry_count}")
            if r.unreferenced_defs:
                print(f"  unreferenced defs : {', '.join(r.unreferenced_defs[:8])}")
            if r.sibling_pairs:
                pairs_fmt = ", ".join(f"{a}~{b} ({score})" for a, b, score in r.sibling_pairs[:6])
                print(f"  sibling-copy pairs: {pairs_fmt}")
            if r.axioms:
                print(f"  custom axioms     : {', '.join(r.axioms)}")


if __name__ == "__main__":
    main()
