# Check the cap-body certificate

The Lean proof is self-contained apart from its pinned Lean and Mathlib dependencies. Install `elan` if necessary. From the repository root:

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean CapBody/Audit.lean
```

On macOS, a fresh package can reuse the dependency snapshot instead of fetching the Mathlib cache. Set `SNAP` to the absolute path to `shared/lean-v4.33.1`, then run `mkdir -p .lake && cp -cR "$SNAP/packages" .lake/packages` from `lean/` in place of `lake exe cache get`. No project objects are needed. [Build receipt](verification/lean-build.log) · [Axiom report](verification/axioms.log).

`CapBody.ten_from_analytic_inputs` prints only `propext`, `Classical.choice` and `Quot.sound`: propositional extensionality, classical choice and quotient soundness. This is an axiom audit of a conditional theorem. It does **not** discharge the three explicit arguments `PolarLaw uniformSphere`, `LensIntegralLaw uniformSphere` and `CoefficientBounds`.

## Replay the calculation

Use Python 3.12 with `python-flint` and SciPy; the tested versions are listed in `scripts/requirements.txt`. An isolated environment can install them with `python -m pip install -r scripts/requirements.txt`. From the repository root:

```sh
out=$(mktemp -d)
python scripts/regenerate.py "$out"
cmp "$out/coefficients.csv" certificates/coefficients.csv
cmp "$out/Numbers.lean" lean/CapBody/Numbers.lean
```

The program computes the coefficient tables at 128 and 256 bits using Arb ball arithmetic. They must agree as integer tables. Another implementation checks the actual Lean literals with complex interval quadrature at 144 bits, independently of the generating closed forms. It checks 50 comparison intervals and all 73 intervals used in the final bound. The endpoint integral statements themselves remain analytic inputs to the Lean theorem.

`coefficients.csv` stores the mesh and three scaled, directed bounds. `summary.json` also contains the old relaxation and the floating-point diagnostics for its 31 branches. In the documented environment the full summary JSON also reproduced byte for byte; the final certificate comparison does not depend on obtaining identical floating-point diagnostics on every platform. [Local replay receipt](verification/regeneration.log).

The repository does not distribute Lean build products, package caches, binaries or profiler output. There are no large SAT proof files or external data downloads to reconstruct here.
