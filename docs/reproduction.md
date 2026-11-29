# Reproduce the two proofs

Run these commands from the repository root. Lean checks both proofs. The [table proof](proof.md) rotates one simplex and uses the coefficient file. The [frame-mixture proof](frame-mixture.md) chooses one of two sets of initial lights; it is in Lean since v1.3.0 and uses neither that file nor the table proof. It can also be read by hand, and its optional checker needs no Lean.

The [Linux verification workflow](../.github/workflows/verify.yml) checks two trees in separate fresh jobs: the commit pushed to main, with both proofs and the two audits below, and the frozen v1.2.0 tag, which has the table proof only. [Run history](https://github.com/Don-Yin/conjecture-cap-body-illumination-4d/actions/workflows/verify.yml).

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

## Build the Lean proofs

Install [elan](https://github.com/leanprover/elan) and make `lake` available. [`lean-toolchain`](../lean/lean-toolchain) selects Lean 4.33.1; [`lake-manifest.json`](../lean/lake-manifest.json) pins Mathlib and its dependencies. The first setup needs a network connection for the pinned tools and Mathlib cache.

```sh
(cd lean && lake exe cache get && LEAN_NUM_THREADS=1 lake build --wfail)
(cd lean && LEAN_NUM_THREADS=1 lake env lean CapBody/Audit.lean && LEAN_NUM_THREADS=1 lake env lean CapBody/TenDirections.lean && LEAN_NUM_THREADS=1 lake env lean CapBody/TwoFrameAssembly.lean)
```

The [build receipt](verification/lean-build.log) uses cached dependencies and fresh project targets: it compiles all 52 modules, the 50 of the `CapBody` library and the two audits, and `--wfail` stops at any warning. The [axiom report](verification/axioms.log) contains the output of the second line: eight declarations from `Audit.lean`, three from `TenDirections.lean`, then three from `TwoFrameAssembly.lean`. `CapBody.all_coefficients` proves all 219 directed comparisons. `CapBody.uniform_polar_law` and `CapBody.uniform_lens_integral_law` prove the two spherical integration laws that v1.1.0 assumed. `CapBody.ten_directions : TenDirectionTarget` applies them and has no hypotheses; the earlier `CapBody.ten_from_spherical_laws` still takes the two laws as arguments. `CapBody.TwoFrames.ten_directions_frame_mixture : TenDirectionTarget` has no hypotheses either. It applies `scalar_budget`, inequality (1) of the [frame-mixture proof](frame-mixture.md) for every radius, and `large_cap_law`, the bound of nine on large caps. For each declaration the report lists propositional extensionality (`propext`), classical choice (`Classical.choice`) and quotient soundness (`Quot.sound`). An axiom list does not show whether a theorem has hypotheses. Read that from the statements in [`TenDirections.lean`](../lean/CapBody/TenDirections.lean) and [`TwoFrameAssembly.lean`](../lean/CapBody/TwoFrameAssembly.lean) and from the target in [`Targets.lean`](../lean/CapBody/Targets.lean), which is unchanged since v1.0.0.

To [replay the compiled declarations](verification/kernel-replay.log) from every module against its imports, run `(cd lean && LEAN_NUM_THREADS=1 lake env leanchecker -v CapBody TwoFrameGeometryAudit BoundaryAudit)`. The receipt lists all 52 modules. This uses Lean's kernel; it is not a second prover.

## Audit the frame-mixture proof

```sh
(cd lean && LEAN_NUM_THREADS=1 lake env lean TwoFrameGeometryAudit.lean && LEAN_NUM_THREADS=1 lake env lean BoundaryAudit.lean)
```

`lake build` already compiles both files, so a failed check fails the build. This line prints their output alone.

[`TwoFrameGeometryAudit.lean`](../lean/TwoFrameGeometryAudit.lean) first derives from `ten_directions_frame_mixture` a statement written with Mathlib notions only, without a definition from this package. It then follows every constant that the theorem depends on, through types, values, constructors and recursors: 51,531 constants, 306 of them from 29 `CapBody` modules ([receipt](verification/two-frame-geometry-audit.log)). None is among 54 listed constants of the table proof, and none is declared in eight of its modules. Ten further modules, with the table certificates and `TenDirections` among them, are not imported at all. As a negative control the same search has to reject the table proof: from `CapBody.ten_of_uniform_rows` it reaches 32 of the listed constants.

[`BoundaryAudit.lean`](../lean/BoundaryAudit.lean) repeats the dependency check with a separately written search, [`RouteCheck.lean`](../lean/CapBody/RouteCheck.lean), which must flag the table proof as well ([receipt](verification/boundary-audit.log)). It also checks inequality (1) in a stronger form: on the closed range $0\le r\le\pi/2$, with the charge of $1/100$ only strictly above the cutoff. Some modules that both proofs use import the table's rows, so the proofs share files; the audits show that no row enters this one.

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
