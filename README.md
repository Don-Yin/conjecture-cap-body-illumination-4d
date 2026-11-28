<p align="center"><img src="docs/figures/logo/banner.png" alt="" width="100%"></p>

# Ten illumination directions suffice for four-dimensional cap bodies

The computer-assisted proof lowers the illumination bound for four-dimensional cap bodies with finitely many tips from [eleven](https://arxiv.org/html/2510.25968v3#Thmtheorem1) to **ten**, without assuming symmetry.

![a rotating three-dimensional slice, a magnified grazing ray, and five direction slots filled one by one](docs/assets/tendirectionssuffice.gif)

a grazing ray misses; an inward ray lights the tip and its hatched side.

**Scope of the Lean proof:** the [theorem](lean/CapBody/Audit.lean) assumes two spherical integration formulas and 146 inequalities. Separate interval arithmetic checks the inequalities.

```sh
(cd lean && lake exe cache get && LEAN_NUM_THREADS=1 lake build)
```

| Read more | |
| --- | --- |
| [Proof and scope](docs/proof.md) | See how the two spherical formulas and the remaining 146 inequalities enter the theorem. |
| [Reproduction](docs/reproduction.md) | Repeat the independent interval computation. |
| [Certificate](certificates/coefficients.csv) | Inspect the coefficients for all 73 intervals. |
| [Axiom report](docs/verification/axioms.log) | Distinguish Lean axioms from the explicit analytic hypotheses. |
| [Licenses](LICENSE) | Don’s code: Apache-2.0; original text, GIF and generated tables: CC-BY-4.0. [Third-party terms](docs/license-audit.md) are unchanged. |

**Author:** Don. AI tools assisted with the search and preparation of the Lean verification.
