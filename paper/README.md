# Manuscript sources

**Kazuki Matoya**

*Strongly Polynomial Weighted Bipartite Matching in $O_\varepsilon(m^{1+\varepsilon})$ Operations by Binary Isolation*

[Read the paper](main.pdf) · [Main LaTeX file](main.tex) · [Paper to Lean](../docs/proof-map.md) · [Proof verification](../verification/near/README.md)

## Build the PDF

Use a TeX Live installation with pdfLaTeX, AMS packages, Palatino (mathpazo), Latin Modern, TikZ, microtype, enumitem, booktabs, fancyhdr, tabularx, caption, hyperref and bookmark. The bibliography is included in [references.tex](references.tex). Figures are drawn in TeX. No shell escape or external data files are required.

From the repository root, run

```sh
bash scripts/paper.sh
```

The script runs three passes and writes `paper/build/main.pdf`. Check the result before updating the distributed `paper/main.pdf`. To build manually in a clean source directory, run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` three times.

## Package the arXiv and Hexagon source

With Python 3, run `python3 scripts/arxiv.py` in the repository root. It creates `dist/weighted-matching-tex.zip` with a single top-level document `main.tex` and its included TeX files. The submission source excludes the proof archive, PDF, logs, repository metadata and this README. The article uses the standard `article` class. The title and author appear in [main.tex](main.tex) and the abstract is in [abstract.tex](abstract.tex).

## Match a manuscript to the proof

The paper records the SHA-256 of [PROOF-SHA256SUMS](../PROOF-SHA256SUMS). For a new revision, stage all relevant source files in Git, run `python3 scripts/checksums.py proof > PROOF-SHA256SUMS` and update the digest in [formal.tex](formal.tex) if it has changed. Verify any new proof and regenerate the evidence before making new verification claims. After building the final PDF and staging the release files, run `python3 scripts/checksums.py release > SHA256SUMS`. In a Git checkout both commands include tracked and non-ignored untracked files. In a source archive the shipped release inventory supplies the list of paths.
