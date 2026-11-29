# Reproduce the two proofs

Run these commands from the repository root. The [hand proof](frame-mixture.md) requires neither Lean nor a coefficient file. The [Lean proof](proof.md) uses the table but not the hand proof or its checker.

The [Linux verification workflow](../.github/workflows/verify.yml) checks the v1.2.0 tag and the main-branch commit in separate fresh jobs. [Run history](https://github.com/Don-Yin/conjecture-cap-body-illumination-4d/actions/workflows/verify.yml).

## Cross-check the hand proof

With Python 3.12 and `python-flint` (tested: 0.9.0), run:

```sh
python -m pip install python-flint==0.9.0
python scripts/check-frame-mixture.py
```

The script uses Arb intervals at 128 and 256 bits. It checks both ends of each of the eight pieces, including both one-sided values at jumps and the limit at infinity. Only the last piece has an interior maximum to test. It rounds the upper bound for each maximum of $10^6 D$ upwards:

```text
0, -30505, -165829, -143783, -86072, -1917, -663, -433
```

[Checker output](verification/frame-mixture.log). No sampling, optimizer or quadrature is involved. The three hand inequalities in the proof give the same sign without software.

## Build the Lean proof

Install [elan](https://github.com/leanprover/elan) and make `lake` available. [`lean-toolchain`](../lean/lean-toolchain) selects Lean 4.33.1; [`lake-manifest.json`](../lean/lake-manifest.json) pins Mathlib and its dependencies. The first setup needs a network connection for the pinned tools and Mathlib cache.

```sh
(cd lean && lake exe cache get && LEAN_NUM_THREADS=1 lake build)
(cd lean && LEAN_NUM_THREADS=1 lake env lean CapBody/Audit.lean && LEAN_NUM_THREADS=1 lake env lean CapBody/TenDirections.lean)
```

The [build receipt](verification/lean-build.log) uses cached dependencies and fresh project targets: it compiles all 35 `CapBody` modules. The [axiom report](verification/axioms.log) contains the output of the second line: eight declarations from `Audit.lean`, then three from `TenDirections.lean`. `CapBody.all_coefficients` proves all 219 directed comparisons. `CapBody.uniform_polar_law` and `CapBody.uniform_lens_integral_law` prove the two spherical integration laws that v1.1.0 assumed. `CapBody.ten_directions : TenDirectionTarget` applies them and has no hypotheses; the earlier `CapBody.ten_from_spherical_laws` still takes the two laws as arguments. For each declaration the report lists propositional extensionality (`propext`), classical choice (`Classical.choice`) and quotient soundness (`Quot.sound`). An axiom list does not show whether a theorem has hypotheses. Read that from the statement in [`TenDirections.lean`](../lean/CapBody/TenDirections.lean) and from the target in [`Targets.lean`](../lean/CapBody/Targets.lean), which is unchanged since v1.0.0.

To [replay the compiled declarations](verification/kernel-replay.log) from every `CapBody` module against its imports, run `(cd lean && LEAN_NUM_THREADS=1 lake env leanchecker -v CapBody)`. The receipt lists all 35 modules. This uses Lean's kernel; it is not a second prover.

## Regenerate the table

This optional cross-check uses Python 3.12, `python-flint` and SciPy. Install the [tested versions](../scripts/requirements.txt) in a Python environment of your choice:

```sh
(
  set -e
  python -m pip install -r scripts/requirements.txt
  out=$(mktemp -d)
  python scripts/regenerate.py "$out"
  cmp "$out/coefficients.csv" certificates/coefficients.csv
  cmp "$out/Numbers.lean" lean/CapBody/Numbers.lean
  python scripts/test_certificate.py
)
```

Arb computes the table at 128 and 256 bits; the rounded integers must agree. A separate implementation integrates the literal Lean rows at 144 bits, independently of the generating closed forms. It checks 50 baseline intervals and the 73 intervals used for ten directions. The test also lowers a miss bound and introduces a gap in separate in-memory copies of the final table; the checker must reject both. Lean does not use this external arithmetic.

The [regeneration receipt](verification/regeneration.log) records byte-for-byte equality of the CSV, the Lean literals and `summary.json` in the tested environment. The summary also has floating-point diagnostics of 31 optimization branches; their bytes can depend on the platform. They do not certify the bound. No project binaries or dependency caches are distributed.
