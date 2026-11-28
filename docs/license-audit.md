# License and attribution audit

The [license by material](../LICENSE) applies [Apache-2.0](../LICENSES/Apache-2.0.txt) to Don's original software and [CC-BY-4.0](../LICENSES/CC-BY-4.0.txt) to his original explanatory text, animation and independently generated certificate data. These are separate scopes, not alternative licenses for the whole package.

| Material | Coverage |
| --- | --- |
| Lean code under `lean/` and Python code under `scripts/` | Apache-2.0. This includes the proof, the interval calculation and the generator. [`Numbers.lean`](../lean/CapBody/Numbers.lean) serializes the independently computed coefficients as Lean declarations. |
| [`coefficients.csv`](../certificates/coefficients.csv), [`summary.json`](../certificates/summary.json) | CC-BY-4.0 for Don's original tables and summary. The [generator](../scripts/capbody/audit.py) computes both the baseline and packing rows; the baseline uses the published model, not an imported coefficient file. The license does not claim ownership of numerical facts. |
| README, [table proof](proof.md), [hand proof](frame-mixture.md), [reproduction guide](reproduction.md), [ten-direction animation](assets/tendirectionssuffice.gif) | CC-BY-4.0 for Don's original text and rendered illustration, including the animation artwork reused in the [icon](figures/logo/icon.png), [banner](figures/logo/banner.png) and [share image](figures/logo/socialpreview.png). The scene draws the cap-body section and grazing ray; it is not a figure from the paper. |

When sharing CC-BY-4.0 material, credit Don, retain the source and [license link](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. The animation renderer requests Helvetica for its labels. The GIF and PNGs contain pixels, not font software; the exact fonts used for every glyph and the share-image lettering are not established by those files. The artwork grant does not cover font files, third-party layers or trademarks. Private rendering sources are not part of this package.

## Sources and dependencies

Andrii Arman, Jaskaran Singh Kaire and Andriy Prymak supply the random rotation and patching argument, the spherical cap intersection formula and the comparison bound of eleven: [Theorem 1, Proposition 4, Lemmas 5–7 and §3](https://arxiv.org/html/2510.25968v3). The hand proof uses a packing bound implied by [Christine Bachoc and Frank Vallentin, Theorem 1.1](https://arxiv.org/html/0708.3947v2#S1.Thmdefi1); its elementary cubic certificate uses the [Delsarte–Goethals–Seidel method](https://doi.org/10.1007/BF03187604). These are attributions of mathematical results. No article text, appendix code, tables or publisher figures from those works are bundled.

[Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and [Lean](https://github.com/leanprover/lean4/tree/v4.33.1) carry their own Apache-2.0 terms. Optional regeneration uses [python-flint](https://github.com/flintlib/python-flint) (version 0.9.0: MIT) and [SciPy](https://github.com/scipy/scipy) (version 1.18.1: BSD terms). Dependencies, including FLINT and HiGHS, are installed separately. No library source, wheel or binary is bundled; a future binary distribution would need its own notice review.
