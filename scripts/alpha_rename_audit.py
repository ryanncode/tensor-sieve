#!/usr/bin/env python3
"""Semantics-preserving alpha-renaming utility for Lean 4 files.

Bijectively renames locally declared `structure`/`inductive` (`T1..`), `def`/`abbrev` (`f1..`),
and `theorem`/`lemma` (`thm1..`) identifiers while leaving Lean keywords, imports, and Mathlib
symbols intact. Optionally strips comments (`--strip-comments`) to separate program semantics
from cognitive/NL cues.
"""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

DECL_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
    r"(structure|inductive|def|abbrev|theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)
BLOCK_COMMENT_RE = re.compile(r"/-.*?-/", re.DOTALL)
LINE_COMMENT_RE = re.compile(r"--[^\n]*")


def alpha_rename(source: str, strip_comments: bool = False) -> tuple[str, dict[str, str]]:
    text = source
    if strip_comments:
        text = BLOCK_COMMENT_RE.sub("", text)
        text = LINE_COMMENT_RE.sub("", text)

    mapping: dict[str, str] = {}
    t_idx = 1
    f_idx = 1
    thm_idx = 1

    for m in DECL_RE.finditer(text):
        kind, name = m.group(1), m.group(2)
        if name in mapping:
            continue
        if kind in ("structure", "inductive"):
            mapping[name] = f"T{t_idx}"
            t_idx += 1
        elif kind in ("def", "abbrev"):
            mapping[name] = f"f{f_idx}"
            f_idx += 1
        else:
            mapping[name] = f"thm{thm_idx}"
            thm_idx += 1

    if not mapping:
        return text, mapping

    # Replace longest identifiers first on word boundaries
    pattern = re.compile(
        r"\b(" + "|".join(re.escape(k) for k in sorted(mapping, key=len, reverse=True)) + r")\b"
    )
    rewritten = pattern.sub(lambda m: mapping[m.group(1)], text)
    return rewritten, mapping


def main() -> None:
    parser = argparse.ArgumentParser(description="Alpha-rename local Lean 4 declarations")
    parser.add_argument("input", type=Path, help="Input .lean file")
    parser.add_argument("--out", type=Path, default=None, help="Write rewritten Lean file to this path")
    parser.add_argument("--map-out", type=Path, default=None, help="Write JSON symbol map to this path")
    parser.add_argument("--strip-comments", action="store_true", help="Strip all Lean comments")
    args = parser.parse_args()

    src = args.input.read_text(encoding="utf-8")
    rewritten, mapping = alpha_rename(src, strip_comments=args.strip_comments)
    if args.map_out:
        args.map_out.write_text(json.dumps(mapping, indent=2) + "\n", encoding="utf-8")
    if args.out:
        args.out.write_text(rewritten, encoding="utf-8")
        print(f"Wrote alpha-renamed Lean file ({len(mapping)} renamed symbols) to {args.out}")
    else:
        print(rewritten)


if __name__ == "__main__":
    main()
