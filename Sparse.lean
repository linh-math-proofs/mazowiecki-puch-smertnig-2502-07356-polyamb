module

public import Defs4
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Sparse: sparse subsets of `ℤ` and the positive-box lemma (Lemma 4.3)

* finite sets are sparse; subsets, finite unions, and integer multiples `N • F` of sparse sets are
  sparse;
* **Lemma 4.3 (positive box).** If `φ_1, …, φ_ν : ℤ^k → ℤ` are nonzero homomorphisms and
  `F_1, …, F_ν ⊆ ℤ` are sparse, some `x ∈ ℤ_{≥1}^k` has `φ_u(x) ∉ F_u` for all `u`
  (`exists_pos_avoid`). Proof by induction on `k`: write `x = (t, y)` with `t = x_0`, so
  `φ_u(x) = ψ_u(y) + t c_u` with `c_u = φ_u(e_0)`. The `u` with `c_u = 0` have `ψ_u ≠ 0` and are
  handled by induction on `y`; for the others, the bad `t` form the finite union of the sparse
  affine preimages `{t : ψ_u(y) + t c_u ∈ F_u}`, which cannot contain every positive integer.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

private lemma fin_Icc (F : Set ℤ) (a b : ℤ) : (F ∩ Set.Icc a b).Finite :=
  (Set.finite_Icc a b).subset Set.inter_subset_right

theorem sparse_of_finite {F : Set ℤ} (hF : F.Finite) : Sparse F := by
  intro ε hε
  refine ⟨⌈(F.ncard : ℝ) / ε⌉₊, fun R hR => ?_⟩
  have h1 : ((F ∩ Set.Icc (-(R : ℤ)) R).ncard : ℝ) ≤ F.ncard := by
    exact_mod_cast Set.ncard_inter_le_ncard_left _ _ hF
  have h2 : (F.ncard : ℝ) / ε ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR)
  rw [div_le_iff₀ hε] at h2
  linarith

theorem Sparse.subset {F G : Set ℤ} (hG : Sparse G) (h : F ⊆ G) : Sparse F := by
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hG ε hε
  refine ⟨R₀, fun R hR => le_trans ?_ (hR₀ R hR)⟩
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ h) (fin_Icc _ _ _)

theorem Sparse.union {F G : Set ℤ} (hF : Sparse F) (hG : Sparse G) : Sparse (F ∪ G) := by
  intro ε hε
  obtain ⟨R₁, h₁⟩ := hF (ε / 2) (by linarith)
  obtain ⟨R₂, h₂⟩ := hG (ε / 2) (by linarith)
  refine ⟨max R₁ R₂, fun R hR => ?_⟩
  have a1 := h₁ R (le_of_max_le_left hR)
  have a2 := h₂ R (le_of_max_le_right hR)
  rw [Set.union_inter_distrib_right]
  have : (((F ∩ Set.Icc (-(R : ℤ)) R) ∪ (G ∩ Set.Icc (-(R : ℤ)) R)).ncard : ℝ) ≤
      (F ∩ Set.Icc (-(R : ℤ)) R).ncard + (G ∩ Set.Icc (-(R : ℤ)) R).ncard := by
    exact_mod_cast Set.ncard_union_le _ _
  linarith

theorem sparse_biUnion {ι : Type} (s : Finset ι) (F : ι → Set ℤ) (h : ∀ i ∈ s, Sparse (F i)) :
    Sparse (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sparse_of_finite Set.finite_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self _ _)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Sparse.of_mul {F : Set ℤ} {N : ℤ} (hN : N ≠ 0) (h : Sparse ((fun z => N * z) '' F)) :
    Sparse F := by
  intro ε hε
  have hM : (0 : ℝ) < N.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hN
  obtain ⟨R₀, hR₀⟩ := h (ε / N.natAbs) (div_pos hε hM)
  refine ⟨R₀, fun R hR => ?_⟩
  have hR' : R₀ ≤ N.natAbs * R :=
    hR.trans (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hN))
  have key := hR₀ _ hR'
  have hle : (F ∩ Set.Icc (-(R : ℤ)) R).ncard ≤
      ((fun z => N * z) '' F ∩ Set.Icc (-((N.natAbs * R : ℕ) : ℤ)) (N.natAbs * R : ℕ)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun z => N * z) ?_ ?_ (fin_Icc _ _ _)
    · rintro z ⟨hz, hz1, hz2⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      have : |N * z| ≤ |N| * R := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hz1, hz2⟩) (abs_nonneg N)
      push_cast
      exact abs_le.mp this
    · intro x _ y _ hxy
      exact mul_left_cancel₀ hN hxy
  have : ((F ∩ Set.Icc (-(R : ℤ)) R).ncard : ℝ) ≤ ε / N.natAbs * ((N.natAbs * R : ℕ) : ℝ) :=
    le_trans (by exact_mod_cast hle) key
  rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ hM.ne'] at this
  exact this


/-! ## Translates and affine preimages of sparse sets -/

/-- A translate `{s : a + s ∈ F}` of a sparse set is sparse. -/
private lemma Sparse.shift {F : Set ℤ} (hF : Sparse F) (a : ℤ) : Sparse {s | a + s ∈ F} := by
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hF (ε / 2) (by linarith)
  refine ⟨max R₀ a.natAbs, fun R hR => ?_⟩
  have hA : a.natAbs ≤ R := le_of_max_le_right hR
  have key := hR₀ (R + a.natAbs) (le_trans (le_of_max_le_left hR) (Nat.le_add_right _ _))
  have hle : ({s | a + s ∈ F} ∩ Set.Icc (-(R : ℤ)) R).ncard ≤
      (F ∩ Set.Icc (-((R + a.natAbs : ℕ) : ℤ)) (R + a.natAbs : ℕ)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun s => a + s) ?_ ?_ (fin_Icc _ _ _)
    · rintro z ⟨hz, hz1, hz2⟩
      refine ⟨hz, ?_⟩
      have h2 := neg_abs_le a
      have h3 := le_abs_self a
      push_cast
      constructor <;> linarith
    · intro x _ y _ hxy
      exact add_left_cancel hxy
  have hA' : (a.natAbs : ℝ) ≤ R := by exact_mod_cast hA
  have : (({s | a + s ∈ F} ∩ Set.Icc (-(R : ℤ)) R).ncard : ℝ) ≤
      ε / 2 * ((R + a.natAbs : ℕ) : ℝ) := le_trans (by exact_mod_cast hle) key
  push_cast at this
  nlinarith

/-- The set of `t` with `a + t b ∈ F` is sparse when `F` is sparse and `b ≠ 0`. -/
private lemma Sparse.affine {F : Set ℤ} (hF : Sparse F) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    Sparse {t | a + t * b ∈ F} := by
  refine Sparse.of_mul hb ((hF.shift a).subset ?_)
  rintro _ ⟨t, ht, rfl⟩
  simpa [mul_comm] using ht

/-- A sparse set misses some positive integer. -/
private lemma Sparse.exists_pos_not_mem {T : Set ℤ} (hT : Sparse T) : ∃ t : ℤ, 1 ≤ t ∧ t ∉ T := by
  by_contra hcon
  push Not at hcon
  obtain ⟨R₀, hR₀⟩ := hT (1 / 2) (by norm_num)
  have key := hR₀ (R₀ + 1) (Nat.le_succ _)
  have hsub : Set.Icc (1 : ℤ) (R₀ + 1 : ℕ) ⊆ T ∩ Set.Icc (-((R₀ + 1 : ℕ) : ℤ)) (R₀ + 1 : ℕ) :=
    fun t ht => ⟨hcon t ht.1, by have h := ht.1; omega, ht.2⟩
  have hc : (Set.Icc (1 : ℤ) (R₀ + 1 : ℕ)).ncard = R₀ + 1 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]; omega
  have hle := Set.ncard_le_ncard hsub (fin_Icc _ _ _)
  rw [hc] at hle
  have : ((R₀ + 1 : ℕ) : ℝ) ≤ 1 / 2 * ((R₀ + 1 : ℕ) : ℝ) := le_trans (by exact_mod_cast hle) key
  push_cast at this
  linarith

/-- **One-dimensional case of Lemma 4.3.** Finitely many nonconstant affine maps
`t ↦ a_u + t b_u` and sparse sets `F_u`: some `t ≥ 1` has `a_u + t b_u ∉ F_u` for all `u`. -/
private lemma exists_pos_avoid_line {ι : Type} (s : Finset ι) (a b : ι → ℤ)
    (hb : ∀ u ∈ s, b u ≠ 0) (F : ι → Set ℤ) (hF : ∀ u ∈ s, Sparse (F u)) :
    ∃ t : ℤ, 1 ≤ t ∧ ∀ u ∈ s, a u + t * b u ∉ F u := by
  obtain ⟨t, ht1, ht⟩ := (sparse_biUnion s (fun u => {t | a u + t * b u ∈ F u})
    fun u hu => (hF u hu).affine (a u) (hb u hu)).exists_pos_not_mem
  refine ⟨t, ht1, fun u hu hmem => ht ?_⟩
  exact Set.mem_biUnion hu hmem

/-! ## Lemma 4.3 by induction on the dimension -/

/-- `y ↦ (0, y)` as an additive map `ℤ^k → ℤ^{k+1}`. -/
private def consZero (k : ℕ) : (Fin k → ℤ) →+ (Fin (k + 1) → ℤ) where
  toFun y := Fin.cons 0 y
  map_zero' := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_add' y y' := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

private lemma cons_eq {k : ℕ} (t : ℤ) (y : Fin k → ℤ) :
    (Fin.cons t y : Fin (k + 1) → ℤ) = t • Pi.single 0 1 + consZero k y := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [consZero]

private lemma map_cons {k : ℕ} (φ : (Fin (k + 1) → ℤ) →+ ℤ) (t : ℤ) (y : Fin k → ℤ) :
    φ (Fin.cons t y) = φ (consZero k y) + t * φ (Pi.single 0 1) := by
  rw [cons_eq, map_add, map_zsmul, smul_eq_mul, add_comm]

private lemma exists_pos_avoid_aux (k : ℕ) : ∀ {ι : Type} (s : Finset ι)
    (φ : ι → ((Fin k → ℤ) →+ ℤ)) (F : ι → Set ℤ), (∀ u ∈ s, φ u ≠ 0) →
    (∀ u ∈ s, Sparse (F u)) → ∃ x : Fin k → ℤ, (∀ j, 1 ≤ x j) ∧ ∀ u ∈ s, φ u x ∉ F u := by
  classical
  induction k with
  | zero =>
    intro ι s φ F hφ _
    refine ⟨fun _ => 1, fun _ => le_rfl, fun u hu => absurd ?_ (hφ u hu)⟩
    refine AddMonoidHom.ext fun x => ?_
    rw [Subsingleton.elim x 0, map_zero]; rfl
  | succ k ih =>
    intro ι s φ F hφ hF
    set c : ι → ℤ := fun u => φ u (Pi.single 0 1)
    set ψ : ι → ((Fin k → ℤ) →+ ℤ) := fun u => (φ u).comp (consZero k)
    obtain ⟨y, hy1, hy⟩ := ih (s.filter fun u => c u = 0) ψ F
      (by
        intro u hu hψ
        rw [Finset.mem_filter] at hu
        refine hφ u hu.1 (AddMonoidHom.ext fun x => ?_)
        rw [← Fin.cons_self_tail x, map_cons]
        have : (φ u) (consZero k (Fin.tail x)) = ψ u (Fin.tail x) := rfl
        have hc0 : φ u (Pi.single 0 1) = 0 := hu.2
        rw [this, hψ, hc0]; simp)
      (fun u hu => hF u (Finset.mem_filter.mp hu).1)
    obtain ⟨t, ht1, ht⟩ := exists_pos_avoid_line (s.filter fun u => c u ≠ 0)
      (fun u => ψ u y) c (fun u hu => (Finset.mem_filter.mp hu).2) F
      (fun u hu => hF u (Finset.mem_filter.mp hu).1)
    refine ⟨Fin.cons t y, fun j => Fin.cases ht1 (fun j => hy1 j) j, fun u hu => ?_⟩
    rw [map_cons]
    by_cases hc : c u = 0
    · have := hy u (Finset.mem_filter.mpr ⟨hu, hc⟩)
      have hc' : φ u (Pi.single 0 1) = 0 := hc
      rw [hc', mul_zero, add_zero]
      exact this
    · exact ht u (Finset.mem_filter.mpr ⟨hu, hc⟩)

/-- **Lemma 4.3 (positive box).** -/
theorem exists_pos_avoid {k ν : ℕ} (φ : Fin ν → ((Fin k → ℤ) →+ ℤ)) (hφ : ∀ u, φ u ≠ 0)
    (F : Fin ν → Set ℤ) (hF : ∀ u, Sparse (F u)) :
    ∃ x : Fin k → ℤ, (∀ j, 1 ≤ x j) ∧ ∀ u, φ u x ∉ F u := by
  obtain ⟨x, hx1, hx⟩ := exists_pos_avoid_aux k Finset.univ φ F (fun u _ => hφ u)
    (fun u _ => hF u)
  exact ⟨x, hx1, fun u => hx u (Finset.mem_univ u)⟩

end MazowieckiPuchSmertnig2502
