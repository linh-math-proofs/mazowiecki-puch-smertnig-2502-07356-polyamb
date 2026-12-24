module

public import Series
public import AutClosure
public import AutCauchy
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# SpanLemmas: the spans `ratSpan`, `paSpan`, `polyaSpan` of `Ω`-valued series

For a field extension `Ω / K`:

* `mat_entry_mem_ratSpan` — entries of `M(w)` for an automaton over `K` lie in `ratSpan`;
* `polyaSpan_le_paSpan` — by Bell–Smertnig, `polyaSpan ≤ paSpan` (nonempty finite alphabet);
* `cauchyLetter_mem_paSpan` — `paSpan` is closed under Cauchy products with a letter
  (bilinearity of `cauchyLetter` and Lemma 6.1);
* `isPolyAmb_of_mem_paSpan` — **descent**: if the image in `Ω` of a `K`-valued series lies in
  `paSpan`, the series itself is recognised by a polynomially ambiguous automaton over `K`
  (apply a `K`-linear functional `π : Ω → K` with `π 1 = 1`; last step of the proof of
  Theorem 1(a)).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

open Matrix

variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] {Sig : Type}

theorem mat_entry_mem_ratSpan (A : WeightedAutomaton K Sig) (p q : Fin A.d) :
    (fun w => algebraMap K Ω (A.mat w p q)) ∈ ratSpan K Ω Sig :=
  Submodule.subset_span ⟨_, isRational_mat_entry A p q, rfl⟩

theorem polyaSpan_le_paSpan (hBS : BellSmertnigPolya) [Fintype Sig] [Nonempty Sig] :
    polyaSpan K Ω Sig ≤ paSpan K Ω Sig := by
  apply Submodule.span_mono
  rintro h ⟨g, hg, rfl⟩
  exact ⟨g, isPolyAmb_of_isPolyaSeries hBS hg, rfl⟩

section Cauchy

variable {R : Type} [CommSemiring R]

private lemma cauchyLetter_add_left (f g h : List Sig → R) (a : Sig) :
    cauchyLetter (f + g) h a = cauchyLetter f h a + cauchyLetter g h a := by
  funext w
  simp only [cauchyLetter, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

private lemma cauchyLetter_add_right (f g h : List Sig → R) (a : Sig) :
    cauchyLetter h (f + g) a = cauchyLetter h f a + cauchyLetter h g a := by
  funext w
  simp only [cauchyLetter, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

private lemma cauchyLetter_smul_left (c : R) (f h : List Sig → R) (a : Sig) :
    cauchyLetter (c • f) h a = c • cauchyLetter f h a := by
  funext w
  simp only [cauchyLetter, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [mul_assoc]

private lemma cauchyLetter_smul_right (c : R) (f h : List Sig → R) (a : Sig) :
    cauchyLetter h (c • f) a = c • cauchyLetter h f a := by
  funext w
  simp only [cauchyLetter, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [mul_left_comm]

private lemma cauchyLetter_zero_left (h : List Sig → R) (a : Sig) :
    cauchyLetter 0 h a = 0 := by
  funext w
  simp [cauchyLetter]

private lemma cauchyLetter_zero_right (h : List Sig → R) (a : Sig) :
    cauchyLetter h 0 a = 0 := by
  funext w
  simp [cauchyLetter]

end Cauchy

private lemma cauchyLetter_algebraMap (g g' : List Sig → K) (a : Sig) :
    cauchyLetter (fun w => algebraMap K Ω (g w)) (fun w => algebraMap K Ω (g' w)) a =
      fun w => algebraMap K Ω (cauchyLetter g g' a w) := by
  funext w
  simp only [cauchyLetter, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

private lemma cauchyLetter_gen_mem {g : List Sig → K} (hg : IsPolyAmb K g)
    {h₂ : List Sig → Ω} (hh₂ : h₂ ∈ paSpan K Ω Sig) (a : Sig) :
    cauchyLetter (fun w => algebraMap K Ω (g w)) h₂ a ∈ paSpan K Ω Sig := by
  induction hh₂ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g', hg', rfl⟩ := hx
    rw [cauchyLetter_algebraMap]
    exact Submodule.subset_span ⟨_, hg.cauchyLetter hg' a, rfl⟩
  | zero => rw [cauchyLetter_zero_right]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [cauchyLetter_add_right]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [cauchyLetter_smul_right]; exact Submodule.smul_mem _ c hx

theorem cauchyLetter_mem_paSpan {h₁ h₂ : List Sig → Ω} (hh₁ : h₁ ∈ paSpan K Ω Sig)
    (hh₂ : h₂ ∈ paSpan K Ω Sig) (a : Sig) : cauchyLetter h₁ h₂ a ∈ paSpan K Ω Sig := by
  induction hh₁ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact cauchyLetter_gen_mem hg hh₂ a
  | zero => rw [cauchyLetter_zero_left]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [cauchyLetter_add_left]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [cauchyLetter_smul_left]; exact Submodule.smul_mem _ c hx

/-- Every `K`-linear functional applied pointwise to an element of `paSpan` gives a
polynomially ambiguous series over `K`. -/
private lemma isPolyAmb_comp_of_mem_paSpan {h : List Sig → Ω} (hh : h ∈ paSpan K Ω Sig) :
    ∀ φ : Ω →ₗ[K] K, IsPolyAmb K (fun w => φ (h w)) := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    intro φ
    have : (fun w => φ (algebraMap K Ω (g w))) = φ 1 • g := by
      funext w
      simp [Algebra.algebraMap_eq_smul_one, mul_comm]
    rw [this]
    exact hg.smul _
  | zero =>
    intro φ
    have : (fun w => φ ((0 : List Sig → Ω) w)) = 0 := by funext w; simp
    rw [this]; exact isPolyAmb_zero
  | add x y _ _ hx hy =>
    intro φ
    have : (fun w => φ ((x + y) w)) = (fun w => φ (x w)) + (fun w => φ (y w)) := by
      funext w; simp
    rw [this]; exact (hx φ).add (hy φ)
  | smul c x _ hx =>
    intro φ
    have := hx (φ.comp (LinearMap.mulLeft K c))
    simpa using this

theorem isPolyAmb_of_mem_paSpan {f : List Sig → K}
    (hf : (fun w => algebraMap K Ω (f w)) ∈ paSpan K Ω Sig) : IsPolyAmb K f := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K Ω, φ 1 ≠ 0 :=
    Module.Projective.exists_dual_ne_zero K one_ne_zero
  have h := isPolyAmb_comp_of_mem_paSpan hf ((φ 1)⁻¹ • φ)
  convert h using 1
  funext w
  simp [Algebra.algebraMap_eq_smul_one, hφ]

end MazowieckiPuchSmertnig2502
