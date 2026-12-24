module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Sandwich: Lemma 3.2 (the sandwich identity)

**Lemma 3.2.** Let `μ : Sig^* → M_n(Ω)` be multiplicative with `span μ(Sig^*) = M_n(Ω)` and let
`E = μ(w₀) ≠ 0`.  Then `1 = ∑_a c_a μ(y_a) E μ(y'_a)` for finitely many `c_a ∈ Ω` and words
`y_a, y'_a`: `span(S E S)` is a nonzero two-sided ideal of the simple ring `M_n(Ω)` (it is stable
under multiplication by `S` on both sides, hence by `span S = M_n(Ω)`), so it contains `1`.
Inserting this identity on both sides of `μ(w)` gives
`μ(w) = ∑_{a,a'} c_a c_{a'} μ(y_a) (E μ(y'_a w y_{a'}) E) μ(y'_{a'})`.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {n : ℕ}

/-- The span of the "sandwiches" `μ y * E * μ y'` absorbs every product `A * E * B`, because
`span μ(Sig^*) = M_n(Ω)` and the product is bilinear in `(A, B)`. -/
private lemma mul_mul_mem_span {Sig : Type} (μ : List Sig → Matrix (Fin n) (Fin n) Ω)
    (hspan : Submodule.span Ω (Set.range μ) = ⊤) (E A B : Matrix (Fin n) (Fin n) Ω) :
    A * E * B ∈ Submodule.span Ω
      (Set.range fun p : List Sig × List Sig => μ p.1 * E * μ p.2) := by
  set I := Submodule.span Ω
      (Set.range fun p : List Sig × List Sig => μ p.1 * E * μ p.2)
  have hA : ∀ A ∈ Submodule.span Ω (Set.range μ), ∀ y', A * E * μ y' ∈ I := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      intro y'
      exact Submodule.subset_span ⟨(y, y'), rfl⟩
    | zero => intro y'; simp
    | add x z _ _ hx hz => intro y'; rw [add_mul, add_mul]; exact I.add_mem (hx y') (hz y')
    | smul a x _ hx => intro y'; rw [smul_mul_assoc, smul_mul_assoc]; exact I.smul_mem a (hx y')
  have hB : ∀ B ∈ Submodule.span Ω (Set.range μ), A * E * B ∈ I := by
    intro B hB
    induction hB using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y', rfl⟩ := hx
      exact hA A (by rw [hspan]; trivial) y'
    | zero => simp
    | add x z _ _ hx hz => rw [mul_add]; exact I.add_mem hx hz
    | smul a x _ hx => rw [mul_smul_comm]; exact I.smul_mem a hx
  exact hB B (by rw [hspan]; trivial)

/-- **Lemma 3.2 (sandwich identity).** -/
theorem exists_sandwich {Sig : Type} (μ : List Sig → Matrix (Fin n) (Fin n) Ω) (h1 : μ [] = 1)
    (hmul : ∀ u v, μ (u ++ v) = μ u * μ v) (hspan : Submodule.span Ω (Set.range μ) = ⊤)
    (w₀ : List Sig) (hw₀ : μ w₀ ≠ 0) :
    ∃ (m : ℕ) (c : Fin m → Ω) (y y' : Fin m → List Sig),
      ∑ i, c i • (μ (y i) * μ w₀ * μ (y' i)) = 1 := by
  set E := μ w₀
  -- A nonzero entry `E k l` of `E`.
  obtain ⟨k, l, hkl⟩ : ∃ k l, E k l ≠ 0 := by
    by_contra h
    push Not at h
    exact hw₀ (Matrix.ext h)
  set I := Submodule.span Ω
      (Set.range fun p : List Sig × List Sig => μ p.1 * E * μ p.2)
  -- `1 = ∑ᵢ (E k l)⁻¹ • e_{ik} E e_{li}` lies in the two-sided span `I`.
  have h1I : (1 : Matrix (Fin n) (Fin n) Ω) ∈ I := by
    have hone : (1 : Matrix (Fin n) (Fin n) Ω) =
        ∑ i, (E k l)⁻¹ • (Matrix.single i k (1 : Ω) * E * Matrix.single l i 1) := by
      simp only [Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single,
        smul_eq_mul, inv_mul_cancel₀ hkl]
      exact (Matrix.sum_single_one).symm
    rw [hone]
    exact I.sum_mem fun i _ => I.smul_mem _ (mul_mul_mem_span μ hspan E _ _)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1I
  -- Re-index the finitely supported combination by `Fin m`.
  let e := c.support.equivFin
  refine ⟨c.support.card, fun i => c (e.symm i), fun i => (e.symm i).1.1,
    fun i => (e.symm i).1.2, ?_⟩
  rw [← hc, Finsupp.sum, ← Finset.sum_coe_sort c.support]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

end MazowieckiPuchSmertnig2502
