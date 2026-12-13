# tensor-sieve

`tensor-sieve` is a Lean 4 proof library and Python experiment suite for studying discrete arithmetic operators, indefinite Krein-space symmetries, and finite-field bounds linked to the spacing of Riemann zeta zeros. Interactive browser visualizations run directly at **[ryanncode.github.io/krein](https://ryanncode.github.io/krein/)** ([GRH Prototype](https://ryanncode.github.io/krein/?tab=alpoge_toy) · companion Rust/WASM repo [`krein`](https://github.com/ryanncode/krein)).

- **`TensorSieve` & `PTSymmetry`** formalize finite divisor-slice matrices, trace formulas, and real Krein-space ($J$-self-adjoint) structure alongside numerical eigenvalue probes comparing prime-graph spectra against Gaussian Unitary Ensemble (GUE) spacing.
- **`AlpogeToy`** formalizes the finite-field prototype behind Levent Alpöge's November 2026 `remark.pdf` ($qN = M^k + R$, Hasse hyperderivative Stepanov bounds, and finite Weil seesaw duality).
- **Build guarantees:** All compiled Lean 4 targets (`TensorSieve`, `PTSymmetry`, `AlpogeToy`, Lean `v4.32.0`) pass `lake test` with `AutomatedAxiomGuard` confirming zero `sorry`, zero `native_decide`, zero `unsafe` definitions, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Unproved exploratory sketches remain quarantined inside `TensorSieve/Speculative/` and excluded from the build.

## Key Results & Diagnostics

Adjacent eigenvalue spacing ratios $\langle r \rangle = \langle \min(s_n, s_{n+1}) / \max(s_n, s_{n+1}) \rangle$ (with gaps $s_n = E_{n+1} - E_n$) avoid unfolding sensitivity and separate integrable prime graphs from non-separable arithmetic coupling:

| Spectrum Type / Experiment | Mean Spacing Ratio $\langle r \rangle$ | Observation |
|---|---:|---|
| Poisson baseline (uncorrelated levels) | `0.3863` | Separable single-prime step chains stay within `[0.25, 0.41]` even with complex phases or weights $\ln p / \sqrt{p}$ |
| GOE baseline (real symmetric) | `0.5307` | Real part of slice matrix alone preserves time-reversal symmetry |
| GUE baseline (complex Hermitian) | `0.5996` | Non-separable ordering phase $a > b$ in `H` breaks time reversal; largest slice of `510510` gives `0.5946` (same-dim GUE control `0.5962`) |

Two additional findings anchor the rest of the repository:
- **Real vs. complex Krein spectra:** On any single divisor slice (constant $\Omega(x)$), $J = \pm I$ makes $C = \pm H$ Hermitian with purely real eigenvalues (`TensorSieve/Theorem.lean`). Coupling adjacent slices introduces $\pm 1$ parity sectors, producing an indefinite Krein space where $C = JH$ remains $J$-self-adjoint while off-axis eigenvalues split into conjugate pairs on zero-norm eigenvectors (`krein_eigenvalue_real_of_non_isotropic`).
- **Independent explicit-formula check:** Using prime powers up to `1000`, `scripts/verify_riemann_zeros.py` recovers the first 10 Riemann zeta zero heights ($\gamma_1 \approx 14.13$ through $\gamma_{10} \approx 49.77$) with mean relative error below `0.25%`.

![Slice Eigenvalue Diagnostics](assets/spectrum_visualization.png)

![Riemann Zero Resonance Spectrum](assets/zeros_resonance.png)

## Quick Start

Fetch the prebuilt Mathlib cache, compile all Lean targets, and run the test suite (including `#print axioms` checks and the full-environment `AutomatedAxiomGuard` enforced by [CI](.github/workflows/lean_action_ci.yml)):

```bash
lake exe cache get
lake build
lake test
```

Run the finite-field oracle, spectral spacing probe, and slice visualizer using only the Python standard library (automatically using NumPy and Matplotlib when installed):

```bash
python3 scripts/toy_field_oracle.py
python3 scripts/adelic_operator_probe.py --max-dim 24 --trials 6
python3 scripts/visualize_spectrum.py
```

Run the independent Weil explicit-formula resonance check (requires NumPy; `mpmath` and `matplotlib` optional):

```bash
python3 scripts/verify_riemann_zeros.py --primorial 1000 --num-zeros 10
```

## How the Models Work

### Divisor-Slice Krein Operators (`TensorSieve` / `PTSymmetry`)

Starting from a composite integer (such as `30 = 2 × 3 × 5`), dividing repeatedly by distinct prime factors produces horizontal layers ("slices", e.g., `15, 10, 6`) of constant total prime-factor multiplicity $\Omega(x) = \sum_p v_p(x)$.

On each slice, `TensorSieve/Operator.lean` (`crossBranchAmplitude`) defines a complex Hermitian matrix $H$ using the $p$-adic L1 distance $d(a, b) = \sum_p \lvert v_p(a) - v_p(b) \rvert$:

$$
H_{ab} = \begin{cases}
(-1)^{\Omega(\gcd(a,b))}\bigl(\Omega(\gcd(a,b)) - d(a,b)\bigr) + i \cdot \mathrm{sgn}(a - b) d(a,b), & d(a,b) \le \Omega(\gcd(a,b)), \\
0, & d(a,b) > \Omega(\gcd(a,b)),
\end{cases}
$$

where $\mathrm{sgn}(a - b)$ evaluates to `+1` for $a > b$, `0` for $a = b$, and `-1` for $a < b$, fixing the sign of the off-diagonal phase (`+i d(a,b)` vs. `-i d(a,b)`). That phase breaks time-reversal symmetry while keeping $H^* = H$, which is required to leave the GOE class toward GUE level repulsion. Assigning each integer its parity sign (`+1` when $\Omega(x)$ is even and `-1` when it is odd) yields a diagonal involution $J$ and a $J$-self-adjoint Krein operator $C$:

$$
J = \mathrm{diag}\bigl((-1)^{\Omega(x)}\bigr), \qquad C = JH, \qquad JC = C^*J.
$$

### Finite-Field Prototype (`AlpogeToy`)

`AlpogeToy` formalizes the finite-field prototype behind Alpöge's `remark.pdf`: additive character orthogonality and Parseval scaling over path quadrics (`qN = M^k + R`), division-free Hasse hyperderivative calculus working past $k \ge p$, local-ring Stepanov zero-counting bounds, finite Weil–Fourier seesaw adjointness, and kernel-verified witness polynomials (including `ecP29_stepanov_bound_from_phi`, certifying via `decide +kernel` that an explicit degree-`138` polynomial over $\mathbb{F}_{29}$ vanishes to Hasse order $\ge 6$ on all `17` target points).

## Repository Layout

| Component | Contents & Main Results |
|---|---|
| [`TensorSieve/`](TensorSieve/) | Hermitian slice matrix & Krein reality theorem (`Operator.lean`), closed-form single-slice trace formulas (`Theorem.lean`), `PTSymmetry` slice bridge (`KreinBridge.lean`), prime-step graph traces (`DiscreteTrace.lean`), divisibility termination (`Kinematics.lean`), coprimality & $\Lambda$-ring helpers (`PunctureMask.lean`, `FTNILO.lean`, `LambdaRing.lean`, `F1Descent.lean`, `GaloisRepresentation.lean`). Excluded exploratory sketches live in [`TensorSieve/Speculative/`](TensorSieve/Speculative/). |
| [`PTSymmetry/`](PTSymmetry/) | Standalone real Krein-space typeclass library covering Minkowski signature checks, fundamental symmetry $J$, induced Majorant Hilbert space, $P^\pm$ projections, and Gupta–Bleuler quotient metric well-definedness (the unimplemented `Physics/WaveOperator.lean` stub is excluded). |
| [`AlpogeToy/`](AlpogeToy/) | Finite-field prototype: character orthogonality & discrete Parseval (`FiniteFieldChars.lean`), `qN = M^k + R` identity (`PathQuadricParseval.lean`), Hasse hyperderivative Leibniz rule at $k \ge p$ (`HasseHyperderivative.lean`), Stepanov local-ring counting (`FrobeniusWronskian.lean`), finite Weil–Fourier Gram bridge & seesaw duality (`FiniteWeilTheta.lean`), and kernel-checked `ec_p29`/`ec_p5_ext2` witness proofs (`CertificateSchema.lean`, `FixtureContract.lean`). |
| [`scripts/`](scripts/), [`cmd/`](cmd/) & [`tests/`](tests/) | Python eigenvalue/resonance probes (`scripts/`), Lean CSV generator (`cmd/Main.lean` writing `data/data.csv`), and [`tests/Tests.lean`](tests/Tests.lean) (unit assertions, `#print axioms`, and `AutomatedAxiomGuard`). |
