<p align="center"><img src="docs/figures/logo/banner.png" alt="" width="100%"></p>

# illumination of 4d cap bodies

**Ten directions suffice** to illuminate every four-dimensional cap body with finitely many tips, without assuming symmetry. Version 1.3.0 adds a [second complete Lean proof](lean/CapBody/TwoFrameAssembly.lean) of this improvement on the [bound of eleven by Arman, Kaire and Prymak](https://arxiv.org/html/2510.25968v3#Thmtheorem1). It uses neither the 73-row table of the [first proof](lean/CapBody/TenDirections.lean) nor its conclusion. The exact number required in the worst case remains undetermined.

![a rotating three-dimensional slice, a magnified grazing ray, and five direction slots filled one by one](docs/assets/tendirectionssuffice.gif)

a grazing ray misses; an inward ray lights the tip and its hatched side.

| Lean proof | What to check |
| --- | --- |
| [Choose one of two frames](docs/frame-mixture.md) | Start with five simplex directions or eight signed coordinate directions, and add one light per missed tip. The expected total is at most 10.99, so some choice uses at most ten. New in v1.3.0: [`ten_directions_frame_mixture`](lean/CapBody/TwoFrameAssembly.lean). An [audit](docs/verification/two-frame-geometry-audit.log) follows every constant its proof depends on and finds no table row and no earlier ten-direction theorem. The argument is also written as a hand proof: three inequalities, with an optional [interval checker](scripts/check-frame-mixture.py) for all radii. |
| [Rotate one simplex](docs/proof.md) | [`ten_directions`](lean/CapBody/TenDirections.lean), unchanged since [v1.2.0](https://doi.org/10.5281/zenodo.24636387). The kernel proves the two spherical integration laws assumed in [v1.1.0](https://doi.org/10.5281/zenodo.24632574) and checks all 219 bounds in the [73-row table](certificates/coefficients.csv). |

[Reproduce either route](docs/reproduction.md) · [Axiom report](docs/verification/axioms.log) · [Cite v1.3.0](https://doi.org/10.5281/zenodo.24640829)

**Author:** Don Yin. AI tools assisted with search and verification. [Licenses](LICENSE): Apache-2.0 for his code; CC-BY-4.0 for his original text, GIF and generated tables. [Third-party terms](docs/license-audit.md) are unchanged.
