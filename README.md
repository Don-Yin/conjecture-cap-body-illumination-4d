<p align="center"><img src="docs/figures/logo/banner.png" alt="" width="100%"></p>

# illumination of 4d cap bodies

**Ten directions suffice** to illuminate every four-dimensional cap body with finitely many tips, without assuming symmetry. Version 1.2.0 gives a [complete Lean proof](lean/CapBody/TenDirections.lean) of this improvement on the [bound of eleven by Arman, Kaire and Prymak](https://arxiv.org/html/2510.25968v3#Thmtheorem1). The exact number required in the worst case remains undetermined.

![a rotating three-dimensional slice, a magnified grazing ray, and five direction slots filled one by one](docs/assets/tendirectionssuffice.gif)

a grazing ray misses; an inward ray lights the tip and its hatched side.

| Proof | What to check |
| --- | --- |
| [Hand proof: choose one of two frames](docs/frame-mixture.md) | Start with five simplex directions or eight signed coordinate directions. Three inequalities give an expected total below eleven without a table or software. An optional [interval checker](scripts/check-frame-mixture.py) covers all radii. |
| [Lean proof: rotate one simplex](docs/proof.md) | The kernel proves the two spherical integration laws assumed in [v1.1.0](https://doi.org/10.5281/zenodo.24632574) and checks all 219 bounds in the [73-row table](certificates/coefficients.csv). The separate hand proof is unchanged. |

[Reproduce either route](docs/reproduction.md) · [Axiom report](docs/verification/axioms.log) · [Cite v1.2.0](https://doi.org/10.5281/zenodo.24636387)

**Author:** Don. AI tools assisted with search and verification. [Licenses](LICENSE): Apache-2.0 for Don’s code; CC-BY-4.0 for his original text, GIF and generated tables. [Third-party terms](docs/license-audit.md) are unchanged.
