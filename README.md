# Sharp asymptotic list strong edge coloring of bipartite graphs

Qian Peng and Peiwei Wu. *Sharp asymptotic list strong edge coloring of bipartite graphs*. Preprint, December 10, 2026. [Manuscript (PDF)](paper/asymptotic-list-brualdi-quinn.pdf) · [TeX source](paper/main.tex) · [Citation metadata](CITATION.cff)

For every positive ε, a finite simple bipartite graph of side maximum degrees a ≥ b ≥ 1 can be strongly edge-colored from arbitrary lists of size ⌈(1 + ε)ab⌉ once a is sufficiently large in terms of ε. The bound is uniform in the smaller degree and in graph order. Complete bipartite graphs attain its leading constant.

The proof assigns each color to mutually compatible stars with bounded shares on individual edges. A conditional component identity controls the expected load and the probability of winning a packet of leaves. Localizing the slot choices allows simultaneous coverage of every list by the Lovász local lemma. Hall's theorem then supplies distinct color representatives at each center. On blow-ups of crowns the share cost has an exact formula. With each share capped at 1/2, the five-by-five crown has normalized cost 5/4, and its smallest support of cost greater than one has 16 edges.

## Verification

Run the standalone verifier with Python 3.8 or later. It uses the standard library and writes a deterministic JSON report.

```sh
python3 scripts/verify_list_brualdi_quinn.py --output scripts/verification_summary.json
```

The analytic sampling and list-coloring theorems are proved in the manuscript. The finite host classification in Proposition 5 uses exact rational primal and dual certificates. The remaining calculations exercise specific components of the proof.

| Calculation | Coverage |
| --- | --- |
| Conditional component law | 47,763 atoms on all labeled heavy graphs with one to five vertices. Rational joint masses at p = 1/3 and polynomial coefficients for variable p are checked. |
| Packet assignments | Every center subset and all 459 good-center orders on five hosts, one seeded permutation family per order, every slot, and 1,119 bounded-radius replays. |
| Large packet instance | All 64 center samples with a = 65,548, b = 3, K = 128 and 536 slots. The smallest scaled marginal is 1,032,381/1,097,728. |
| Finite caps | All 177 maximal representatives left by the elementary reductions through order ten. There are 55 below order ten. The crown occurs at representative 159 and is the only exception. |
| Crown and plane checks | A 16-edge support of cost 17/16, 42 instances of the crown formula, and full and sparse flag supports in PG(2,q) for q = 2, 3, 4, 5. |
| Integral colorings | Four colorings checked on all ambient conflicts, with 24, 21, 20 and 17 edges. The last uses 400 packet samples and prescribed 320-name lists. |

The four-row half-graph uses a load cutoff below its maximum degree to exercise deletion. Some of its edges consequently receive zero in every sample. The exact fractions and enumeration counts are in the [verification summary](scripts/verification_summary.json).

## Building the paper

The figures and bibliography are included in the TeX file. With Tectonic installed, run the following commands from the repository root.

```sh
build_dir=$(mktemp -d)
SOURCE_DATE_EPOCH=1796860800 tectonic -Z deterministic-mode --keep-logs --outdir "$build_dir" paper/main.tex
cp "$build_dir/main.pdf" paper/asymptotic-list-brualdi-quinn.pdf
```

## Authors

Qian Peng is the corresponding author. Email [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au). [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)

Peiwei Wu. [ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)

## Release

Version 1.0.0, December 10, 2026. The preprint proves the asymptotic list product bound and the bounded-radius sampling theorem, and determines the finite share cost on blown-up crowns.

The paper, figures and exposition are licensed under CC BY 4.0. The Python verifier is licensed under MIT. [License terms](LICENSE)
