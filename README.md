<p align="center"><img src="docs/figures/logo/banner.png" alt="" width="100%"></p>

# illumination of 4d cap bodies

**Ten directions suffice** to illuminate every four-dimensional cap body with finitely many tips, without assuming symmetry. This improves the bound of [eleven from Arman, Kaire and Prymak](https://arxiv.org/html/2510.25968v3#Thmtheorem1). Version 1.1.0 gives two routes to the same ten; neither establishes nine or sharpness.

![a rotating three-dimensional slice, a magnified grazing ray, and five direction slots filled one by one](docs/assets/tendirectionssuffice.gif)

a grazing ray misses; an inward ray lights the tip and its hatched side.

| Proof | What to check |
| --- | --- |
| [Hand proof: choose one of two frames](docs/frame-mixture.md) | Start with five simplex directions or eight signed coordinate directions. Three inequalities give an expected total below eleven without a table or software. An optional [interval checker](scripts/check-frame-mixture.py) covers all radii. |
| [Table proof: rotate one simplex](docs/proof.md) | Lean's kernel checks all 219 bounds in the [73 final rows](certificates/coefficients.csv), including the 146 assumed in v1.0.0. The [theorem](lean/CapBody/Audit.lean) now assumes only **two spherical integration laws**. It does not formalize the hand proof. |

[Reproduce either route](docs/reproduction.md) · [Axiom report](docs/verification/axioms.log) · [Cite v1.1.0](https://doi.org/10.5281/zenodo.24632574)

**Author:** Don. AI tools assisted with search and verification. [Licenses](LICENSE): Apache-2.0 for Don’s code; CC-BY-4.0 for his original text, GIF and generated tables. [Third-party terms](docs/license-audit.md) are unchanged.
