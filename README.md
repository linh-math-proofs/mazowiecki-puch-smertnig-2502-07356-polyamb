# Polynomially Ambiguous Weighted Automata over Fields: A Proof of the Mazowiecki–Puch–Smertnig Eigenvalue Conjectures

[![Palomar Verified (PALOMAR-2026-12-24-000277)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000277&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/mazowiecki-puch-smertnig-2502-07356-polyamb/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/mazowiecki-puch-smertnig-2502-07356-polyamb/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-24-000277](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000277&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25543466](https://doi.org/10.5281/zenodo.25543466)  
**Source Problem:** [arXiv:2502.07356](https://arxiv.org/abs/2502.07356)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000277&version=1)

## Quick Idea (Overview)

[![Research Overview (page 1)](OVERVIEW-1.png)](OVERVIEW.pdf)
[![Research Overview (page 2)](OVERVIEW-2.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/mazowiecki-puch-smertnig-2502-07356-polyamb/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/mazowiecki-puch-smertnig-2502-07356-polyamb/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25543466)

Mazowiecki, Puch and Smertnig conjectured (STACS 2026, Conjectures 33 and 34) that a function f: Σ* → K recognised by a weighted automaton over a field K is recognised by a polynomially ambiguous one whenever all eigenvalues of the transition matrices M(w) lie in a finitely generated semigroup G ⊆ K̄ with α^N ∈ K for all α ∈ G. Puch and Smertnig had proved this when every transition matrix is invertible. We prove both conjectures over every field, in every characteristic, without assuming minimality. More precisely, f is a K-linear combination of Cauchy products of at most m rational Pólya series, where m is the composition length of the representation, so f is recognised by an automaton with O(|w|^{m−1}) accepting runs. The mechanism is a corner reduction: an element of minimal nonzero rank in each irreducible block cuts out a semigroup of invertible maps that controls the block at the level of series, and unit equations confine that semigroup to finitely many cosets of a block-scalar group.

- **Conditional.** `MazowieckiPuchSmertnig2502.main_target` takes four explicit `Prop` hypotheses ([`UnitEquationChar0`](Challenge.lean#L166), [`DerksenMasserCharP`](Challenge.lean#L180), [`BellSmertnigPolya`](Challenge.lean#L198), [`RadicalFG`](Challenge.lean#L210)) defined in [`Challenge.lean`](Challenge.lean), assumed rather than proved (see [Trust base](#trust-base)).
- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 41 Lean modules (6,862 lines total), including the 226-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (226 lines, SHA-256 `46f9d4fb38b854b2…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks the proof modules. The checked theorem is an implication: `MazowieckiPuchSmertnig2502.main_target` takes the explicit hypotheses [`UnitEquationChar0`](Challenge.lean#L166), [`DerksenMasserCharP`](Challenge.lean#L180), [`BellSmertnigPolya`](Challenge.lean#L198), and [`RadicalFG`](Challenge.lean#L210) as `Prop` arguments, and Lean's kernel checks only that they imply the conclusion. Reading it as an unconditional result additionally requires establishing, as a mathematical obligation outside Lean, that these exact Lean formulations are true (for example, that each follows from the cited published theorem it restates); Lean, Comparator, and the anti-cheating scan do not check this.

| declaration | role | module |
|---|---|---|
| `MazowieckiPuchSmertnig2502.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `MazowieckiPuchSmertnig2502.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `MazowieckiPuchSmertnig2502.main_target` | Theorem A (polynomial ambiguity) / Conjecture 34 of [MPS] |
| `MazowieckiPuchSmertnig2502.inverseGlobalConjecture_holds` | Theorem A, polynomial-ambiguity conclusion |
| `MazowieckiPuchSmertnig2502.InverseGlobalConjecture` | Conjecture 34 of [MPS] for an arbitrary recognising automaton (Corollary B, (4)⇒(1)) |
| `MazowieckiPuchSmertnig2502.EigenvalueSemigroupCondition` | hypotheses (H1) and (H2) |
| `MazowieckiPuchSmertnig2502.WeightedAutomaton.IsPolynomiallyAmbiguous` | polynomial ambiguity (accepting runs bounded by a polynomial in |w|) |
| `MazowieckiPuchSmertnig2502.UnitEquationChar0` | unit equations in characteristic 0 (Evertse; van der Poorten–Schlickewei) |
| `MazowieckiPuchSmertnig2502.DerksenMasserCharP` | unit equations in characteristic p (Derksen–Masser, Theorem 3(1)) |
| `MazowieckiPuchSmertnig2502.BellSmertnigPolya` | rational Pólya series are unambiguous [BS21, Theorem 1.2] |
| `MazowieckiPuchSmertnig2502.RadicalFG` | finite generation of radicals in finitely generated fields of characteristic p [BS21, Lemma 4.3] |
| `MazowieckiPuchSmertnig2502.exists_corner` | Lemma 4.1 (the invertible corner T ⊆ GL(U)) |
| `MazowieckiPuchSmertnig2502.exists_sandwich` | Lemma 4.2, sandwich identity (4.1) |
| `MazowieckiPuchSmertnig2502.sparse_ratios` | Lemma 5.2 (sparse ratios) |
| `MazowieckiPuchSmertnig2502.exists_pos_avoid` | Lemma 5.3 (positive box) |
| `MazowieckiPuchSmertnig2502.exists_nat_not_sum` | Lemma 5.4 (no linear growth) |
| `MazowieckiPuchSmertnig2502.CornerSetting.isDiag_of_charZero` | Lemma 5.5 (diagonalisability in characteristic 0) |
| `MazowieckiPuchSmertnig2502.CornerSetting.ncard_blockProd_ne_zero_le` | Lemma 5.8 (at most r^3 nonzero block products) |
| `MazowieckiPuchSmertnig2502.CornerSetting.exists_permuted_refinement` | Lemma 5.9 (refinements permuted by B) |
| `MazowieckiPuchSmertnig2502.CornerSetting.exists_separating_decomposition` | Lemma 5.11, (P1) and (P2) |
| `MazowieckiPuchSmertnig2502.finite_mod_scalars` | Lemma 5.12 (Burnside finiteness modulo scalars) |
| `MazowieckiPuchSmertnig2502.CornerSetting.structure` | Theorem 5.1 (finitely many cosets A_τΔ with scalars in Γ) |
| `MazowieckiPuchSmertnig2502.irreducible_entries_mem_polyaSpan` | Proposition 6.1 (block entries in the Pólya span) |
| `MazowieckiPuchSmertnig2502.entries_mem_paSpan` | Lemma 3.1 and expansion (7.1), via two-block induction |
| `MazowieckiPuchSmertnig2502.isPolyAmb_of_mem_paSpan` | descent from L to K and assembly of Theorem A(b) |

**Scope:** main_target proves InverseGlobalConjecture (answer = true): for every field K and finite alphabet Σ, if f: Σ* → K is recognised by a weighted automaton all of whose eigenvalues of all M(w) lie in a finitely generated subsemigroup G of the algebraic closure of K with α^N ∈ K for all α ∈ G, then f is recognised by a polynomially ambiguous weighted automaton over K. This is the qualitative conclusion of Theorem A for an arbitrary (not necessarily minimal) recognising automaton, i.e. Conjecture 34 of the source paper. It is conditional on four cited theorems stated as explicit hypotheses: UnitEquationChar0 (Evertse; van der Poorten–Schlickewei), DerksenMasserCharP (Derksen–Masser, Theorem 3(1)), BellSmertnigPolya (Bell–Smertnig, Theorem 1.2) and RadicalFG (Bell–Smertnig, Lemma 4.3).

**Mechanization boundary:** The polynomial-ambiguity conclusion of Theorem A is Lean-verified with the standard axioms only, conditional on four imported theorems taken as explicit hypotheses: unit equations in characteristic 0 (Evertse; van der Poorten–Schlickewei) and in characteristic p (Derksen–Masser, Theorem 3(1)), the Bell–Smertnig theorem that rational Pólya series are unambiguous (Selecta Math. 2021, Theorem 1.2), and finite generation of radicals in finitely generated fields of positive characteristic (Bell–Smertnig, Lemma 4.3). Prose only: the Cauchy-product normal form of Theorem A(a), the explicit exponent m−1 in Theorem A(b), and Corollary B, whose implications (1)⇒(2) and (2)⇒(3) are Theorem 28 and Lemma 35 of the source paper. Exact-arithmetic sanity checks (rank-2 singular irreducible semigroups over Q and F_3(t), a descent example from Q(√2) to Q, and a 4×4 mixed example) are not load-bearing.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-24-000277`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000277&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=41 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `46f9d4fb38b854b2…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/mazowiecki-puch-smertnig-2502-07356-polyamb
cd mazowiecki-puch-smertnig-2502-07356-polyamb
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms MazowieckiPuchSmertnig2502.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`AutCauchy.lean`](AutCauchy.lean), [`AutClosure.lean`](AutClosure.lean), [`Basic.lean`](Basic.lean), [`BlockBound.lean`](BlockBound.lean), [`BlockTri.lean`](BlockTri.lean), [`Burnside.lean`](Burnside.lean), +33 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses;
- for an unconditional reading only: the truth of the explicit hypotheses [`UnitEquationChar0`](Challenge.lean#L166), [`DerksenMasserCharP`](Challenge.lean#L180), [`BellSmertnigPolya`](Challenge.lean#L198), [`RadicalFG`](Challenge.lean#L210) as formulated in [`Challenge.lean`](Challenge.lean).

All proof modules are compiled from source and checked by Lean's kernel.

**Conditional result.** The checked theorem is an implication: `MazowieckiPuchSmertnig2502.main_target` takes the explicit hypotheses [`UnitEquationChar0`](Challenge.lean#L166), [`DerksenMasserCharP`](Challenge.lean#L180), [`BellSmertnigPolya`](Challenge.lean#L198), and [`RadicalFG`](Challenge.lean#L210) as `Prop` arguments, and Lean's kernel checks only that they imply the conclusion. Reading it as an unconditional result additionally requires establishing, as a mathematical obligation outside Lean, that these exact Lean formulations are true (for example, that each follows from the cited published theorem it restates); Lean, Comparator, and the anti-cheating scan do not check this.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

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
