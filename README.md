# Gauge response, chiral curvature, and fermion binding on fluctuating 3+1-dimensional causal dynamical triangulations

Jouni Helminen · Independent Researcher · v1.0.0

Can an irregular four-dimensional lattice support a resolved gauge response and a localized fermion bound to a topological texture? We study quenched four-tori from causal dynamical triangulations (CDT). Two determinations of the photon stiffness, one from boundary twists and one from the Alexander–Whitney cup product, give flat-normalized stiffnesses of 0.487–0.760 across five volumes. On three matched snapshots, both chiral curvature sectors have more extended infrared than ultraviolet modes in their traceless and scalar channels. Four separated overlap sources per mesh reproduce a steeper mean decay as the squared Wilson gap narrows. On twelve independently seeded geometries, the color-loop phase on commuting backgrounds scales approximately quadratically with field strength for an anomalous eight-plet and quartically for the complete Standard Model generation. At fixed temporal aspect the photon stiffness still depends on burn-in. Finally, on spatial slices of two of the photon geometries, a degree-one Skyrmion binds a fermion level that passes through zero as the Yukawa mass increases. Reversing the degree reverses the signed flow. These results concern specified finite-volume operators at fixed lattice spacing.

## Manuscript

Read [the paper](main.pdf). Build from [the source](main.tex) with `latexmk -pdf main.tex` using TeX Live.

## Verification

Reconstructs the table and plot inputs from the bundled observations, compares every rendered page and replays the Lean certificates. Install Python 3.10+, Lean 4.36.0 (with leanchecker), TeX Live and Poppler. From the release directory run

```sh
python3 -B verify_paper.py
```

## License

The manuscript and figures use CC BY 4.0. See [LICENSE](LICENSE) for software terms.
