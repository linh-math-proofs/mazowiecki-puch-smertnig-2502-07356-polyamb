module

public import Series
public import Burnside
public import BlockTri
public import LastExit
public import SpanLemmas

/-!
# Reduction: from arbitrary to irreducible representations (§2 and §6 of the proof)

Let `Ω ⊇ K` be algebraically closed, `Sig` finite, and `ρ : Sig^* → M_d(Ω)` multiplicative whose
entry series lie in `ratSpan K Ω Sig` and whose nonzero eigenvalues lie in a subgroup `Γ ≤ Ωˣ`.
Assume the **irreducible case** `hirr`: whenever such a representation spans the full matrix
algebra, its entry series lie in `paSpan K Ω Sig`.  Then all entry series of `ρ` lie in
`paSpan K Ω Sig` (`entries_mem_paSpan`).

Proof by strong induction on `d`.  If `span ρ(Sig^*) = M_d(Ω)`, apply `hirr`.  Otherwise
Burnside's theorem (`exists_invariant_of_span_ne_top`) gives an invariant subspace `0 < W < Ω^d`,
and `exists_blockTriangular` writes `Q⁻¹ ρ(w) Q = [[A(w), B(w)], [0, D(w)]]` with smaller
multiplicative diagonal blocks `A`, `D`; their entries are `Ω`-combinations of entries of `ρ`
(so lie in `ratSpan`), and their eigenvalues are eigenvalues of `ρ(w)` (`charpoly_reindex_conj`,
`isRoot_charpoly_of_toBlocks₁₁/₂₂`).  By induction the entries of `A` and `D` lie in `paSpan`;
the entries of `B` are combinations of Cauchy products of entries of `A` and `D`
(`lastExit_cauchy`), which lie in `paSpan` by `cauchyLetter_mem_paSpan`; finally the entries of
`ρ(w) = Q [[A, B], [0, D]] Q⁻¹` are `Ω`-combinations of these.  This replaces the
`m`-block expansion of the proof of Theorem 1(a) by an induction on two blocks.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

open Matrix

variable {K : Type} [Field K] {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {Sig : Type}

omit [IsAlgClosed Ω] in
/-- Entries of `X * φ(w) * Y` are `Ω`-linear combinations of entries of `φ(w)`. -/
private lemma combo_mem {m n m' n' : Type} [Fintype m] [Fintype n]
    (P : Submodule Ω (List Sig → Ω)) (φ : List Sig → Matrix m n Ω)
    (hφ : ∀ p q, (fun w => φ w p q) ∈ P) (X : Matrix m' m Ω) (Y : Matrix n n' Ω) (i : m') (j : n') :
    (fun w => (X * φ w * Y) i j) ∈ P := by
  have : (fun w => (X * φ w * Y) i j) = ∑ l : n, ∑ k : m, (X i k * Y l j) • ((fun w => φ w k l) : List Sig → Ω) := by
    funext w
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this]
  exact Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hφ k l)


/-- **Reduction to the irreducible case.** -/
theorem entries_mem_paSpan [Fintype Sig] (Γ : Subgroup Ωˣ)
    (hirr : ∀ (n : ℕ) (μ : List Sig → Matrix (Fin n) (Fin n) Ω), μ [] = 1 →
      (∀ u v, μ (u ++ v) = μ u * μ v) → Submodule.span Ω (Set.range μ) = ⊤ →
      (∀ p q, (fun w => μ w p q) ∈ ratSpan K Ω Sig) →
      (∀ w α, α ≠ 0 → (μ w).charpoly.IsRoot α → ∃ γ ∈ Γ, (γ : Ω) = α) →
      ∀ p q, (fun w => μ w p q) ∈ paSpan K Ω Sig)
    (d : ℕ) (ρ : List Sig → Matrix (Fin d) (Fin d) Ω) (h1 : ρ [] = 1)
    (hmul : ∀ u v, ρ (u ++ v) = ρ u * ρ v)
    (hK : ∀ p q, (fun w => ρ w p q) ∈ ratSpan K Ω Sig)
    (heig : ∀ w α, α ≠ 0 → (ρ w).charpoly.IsRoot α → ∃ γ ∈ Γ, (γ : Ω) = α) :
    ∀ p q, (fun w => ρ w p q) ∈ paSpan K Ω Sig := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  by_cases hspan : Submodule.span Ω (Set.range ρ) = ⊤
  · exact hirr d ρ h1 hmul hspan hK heig
  have hS1 : (1 : Matrix (Fin d) (Fin d) Ω) ∈ Set.range ρ := ⟨[], h1⟩
  have hSmul : ∀ x ∈ Set.range ρ, ∀ y ∈ Set.range ρ, x * y ∈ Set.range ρ := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact ⟨u ++ v, hmul u v⟩
  obtain ⟨W, hW0, hWt, hW⟩ := exists_invariant_of_span_ne_top _ hS1 hSmul hspan
  obtain ⟨d₁, d₂, e, Q, hQ, hd₁, hd₂, htri⟩ := exists_blockTriangular _ W hW0 hWt hW
  have hcard : d = d₁ + d₂ := by simpa using Fintype.card_congr e
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hQQ : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet
  -- the conjugated, reindexed representation
  set ρ' : List Sig → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω :=
    fun w => reindex e e (Q⁻¹ * ρ w * Q) with hρ'
  have hρ'mul : ∀ u v, ρ' (u ++ v) = ρ' u * ρ' v := by
    intro u v
    have : Q⁻¹ * ρ (u ++ v) * Q = (Q⁻¹ * ρ u * Q) * (Q⁻¹ * ρ v * Q) := by
      rw [hmul]
      calc Q⁻¹ * (ρ u * ρ v) * Q = Q⁻¹ * ρ u * 1 * ρ v * Q := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by rw [← hQQ]; simp only [Matrix.mul_assoc]
    simp only [hρ', this, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have hρ'1 : ρ' [] = 1 := by
    simp [hρ', h1, Matrix.nonsing_inv_mul Q hQdet]
  have hρ'tri : ∀ w, (ρ' w).toBlocks₂₁ = 0 := fun w => htri _ ⟨w, rfl⟩
  have hρ'K : ∀ i j, (fun w => ρ' w i j) ∈ ratSpan K Ω Sig := fun i j =>
    combo_mem _ ρ hK Q⁻¹ Q (e.symm i) (e.symm j)
  have hρ'eig : ∀ w α, α ≠ 0 → (ρ' w).charpoly.IsRoot α → ∃ γ ∈ Γ, (γ : Ω) = α := by
    intro w α hα hr
    rw [hρ', charpoly_reindex_conj e Q (ρ w) hQ] at hr
    exact heig w α hα hr
  -- the diagonal and off-diagonal blocks
  set A : List Sig → Matrix (Fin d₁) (Fin d₁) Ω := fun w => (ρ' w).toBlocks₁₁ with hA
  set B : List Sig → Matrix (Fin d₁) (Fin d₂) Ω := fun w => (ρ' w).toBlocks₁₂ with hB
  set D : List Sig → Matrix (Fin d₂) (Fin d₂) Ω := fun w => (ρ' w).toBlocks₂₂ with hD
  have hblk : ∀ w, ρ' w = fromBlocks (A w) (B w) 0 (D w) := by
    intro w
    rw [← hρ'tri w]
    exact (Matrix.fromBlocks_toBlocks (ρ' w)).symm
  have happ : ∀ u v, fromBlocks (A (u ++ v)) (B (u ++ v)) 0 (D (u ++ v)) =
      fromBlocks (A u * A v) (A u * B v + B u * D v) 0 (D u * D v) := by
    intro u v
    rw [← hblk, hρ'mul, hblk u, hblk v, Matrix.fromBlocks_multiply]
    simp
  have hAmul : ∀ u v, A (u ++ v) = A u * A v := fun u v =>
    (Matrix.fromBlocks_inj.mp (happ u v)).1
  have hBmul : ∀ u v, B (u ++ v) = A u * B v + B u * D v := fun u v =>
    (Matrix.fromBlocks_inj.mp (happ u v)).2.1
  have hDmul : ∀ u v, D (u ++ v) = D u * D v := fun u v =>
    (Matrix.fromBlocks_inj.mp (happ u v)).2.2.2
  have h1blk : fromBlocks (A []) (B []) 0 (D []) = fromBlocks 1 0 0 1 := by
    rw [← hblk, hρ'1, Matrix.fromBlocks_one]
  have hA1 : A [] = 1 := (Matrix.fromBlocks_inj.mp h1blk).1
  have hB0 : B [] = 0 := (Matrix.fromBlocks_inj.mp h1blk).2.1
  have hD1 : D [] = 1 := (Matrix.fromBlocks_inj.mp h1blk).2.2.2
  -- induction hypothesis on the diagonal blocks
  have hApa : ∀ p q, (fun w => A w p q) ∈ paSpan K Ω Sig := by
    refine ih d₁ (by omega) A hA1 hAmul (fun p q => hρ'K (.inl p) (.inl q)) ?_
    intro w α hα hr
    exact hρ'eig w α hα (isRoot_charpoly_of_toBlocks₁₁ _ (hρ'tri w) hr)
  have hDpa : ∀ p q, (fun w => D w p q) ∈ paSpan K Ω Sig := by
    refine ih d₂ (by omega) D hD1 hDmul (fun p q => hρ'K (.inr p) (.inr q)) ?_
    intro w α hα hr
    exact hρ'eig w α hα (isRoot_charpoly_of_toBlocks₂₂ _ (hρ'tri w) hr)
  -- the off-diagonal block, by the last-exit expansion
  have hBpa : ∀ i j, (fun w => B w i j) ∈ paSpan K Ω Sig := by
    intro i j
    have hexp : (fun w => B w i j) = ∑ a : Sig, ∑ p : Fin d₁, ∑ q : Fin d₂,
        B [a] p q • cauchyLetter (fun u => A u i p) (fun v => D v q j) a := by
      funext w
      rw [lastExit_cauchy A B D hA1 (fun a w => hAmul [a] w) hB0 (fun a w => hBmul [a] w) w i j]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hexp]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun p _ =>
      Submodule.sum_mem _ fun q _ =>
        Submodule.smul_mem _ _ (cauchyLetter_mem_paSpan (hApa i p) (hDpa q j) a)
  -- reassemble
  have hρ'pa : ∀ i j, (fun w => ρ' w i j) ∈ paSpan K Ω Sig := by
    intro i j
    rcases i with p | p <;> rcases j with q | q
    · exact hApa p q
    · exact hBpa p q
    · have : (fun w => ρ' w (.inr p) (.inl q)) = 0 := by
        funext w
        exact congrFun (congrFun (hρ'tri w) p) q
      rw [this]
      exact Submodule.zero_mem _
    · exact hDpa p q
  have hconj : ∀ k l, (fun w => (Q⁻¹ * ρ w * Q) k l) ∈ paSpan K Ω Sig := by
    intro k l
    simpa [hρ'] using hρ'pa (e k) (e l)
  intro p q
  have hback : (fun w => ρ w p q) = fun w => (Q * (Q⁻¹ * ρ w * Q) * Q⁻¹) p q := by
    funext w
    have : ρ w = Q * (Q⁻¹ * ρ w * Q) * Q⁻¹ := by
      calc ρ w = Q * Q⁻¹ * ρ w * (Q * Q⁻¹) := by rw [hQQ]; simp
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [← this]
  rw [hback]
  exact combo_mem _ _ hconj Q Q⁻¹ p q

end MazowieckiPuchSmertnig2502
