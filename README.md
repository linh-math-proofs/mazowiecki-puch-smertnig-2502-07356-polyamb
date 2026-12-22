# Polynomially Ambiguous Weighted Automata over Fields: A Proof of the Mazowiecki–Puch–Smertnig Eigenvalue Conjectures

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25543466](https://doi.org/10.5281/zenodo.25543466)  
**Source Problem:** [arXiv:2502.07356](https://arxiv.org/abs/2502.07356)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/mazowiecki-puch-smertnig-2502-07356-polyamb/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/mazowiecki-puch-smertnig-2502-07356-polyamb/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25543466)

Mazowiecki, Puch and Smertnig conjectured (STACS 2026, Conjectures 33 and 34) that a function f: Σ* → K recognised by a weighted automaton over a field K is recognised by a polynomially ambiguous one whenever all eigenvalues of the transition matrices M(w) lie in a finitely generated semigroup G ⊆ K̄ with α^N ∈ K for all α ∈ G. Puch and Smertnig had proved this when every transition matrix is invertible. We prove both conjectures over every field, in every characteristic, without assuming minimality. More precisely, f is a K-linear combination of Cauchy products of at most m rational Pólya series, where m is the composition length of the representation, so f is recognised by an automaton with O(|w|^{m−1}) accepting runs. The mechanism is a corner reduction: an element of minimal nonzero rank in each irreducible block cuts out a semigroup of invertible maps that controls the block at the level of series, and unit equations confine that semigroup to finitely many cosets of a block-scalar group.

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Notes

- **AI assistance.** The proof search, computational verification, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_mazowiecki_puch_smertnig_2502_07356_polyamb,
  author       = {Linh V. H. Le},
  title        = {Polynomially Ambiguous Weighted Automata over Fields: A Proof of the Mazowiecki–Puch–Smertnig Eigenvalue Conjectures},
  year         = {2026},
  doi          = {10.5281/zenodo.25543466},
  url          = {https://doi.org/10.5281/zenodo.25543466}
}
```
