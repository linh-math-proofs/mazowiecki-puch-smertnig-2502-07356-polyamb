module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# GammaFacts: finitely generated abelian groups

Facts about a finitely generated subgroup `Γ` of a commutative group `G`, used in §4 and §5:

* the torsion of `Γ` is finite, so there is `e ≥ 1` killing it (`Subgroup.FG.exists_torsion_exp`);
* an element of infinite order is detected by a homomorphism `Γ → ℤ`
  (`Subgroup.FG.exists_hom_ne_one`; `Γ / torsion` is free abelian of finite rank);
* subgroups of `Γ` are finitely generated (`Subgroup.FG.of_le`), also after pulling back along an
  injective homomorphism (`Subgroup.FG.comap_of_injective`);
* if `γ^N ∈ Γ₁` for all `γ ∈ Γ`, then `Γ` is covered by finitely many cosets `g Γ₁`
  (`Subgroup.FG.exists_finite_reps`; `Γ/(Γ ∩ Γ₁)` is finitely generated and killed by `N`).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {G : Type} [CommGroup G]

/-- Every subgroup of a finitely generated abelian group is finitely generated
(`ℤ` is Noetherian). -/
private theorem subgroup_fg_of_fg (K : Type) [CommGroup K] [Group.FG K] (H : Subgroup K) :
    H.FG := by
  have : Module.Finite ℤ (Additive K) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have := isNoetherian_of_isNoetherianRing_of_finite ℤ (Additive K)
  have h1 : (AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup H)).FG :=
    IsNoetherian.noetherian _
  rw [Submodule.fg_iff_addSubgroup_fg] at h1
  rw [Subgroup.fg_iff_add_fg]
  simpa using h1

/-- Subgroups of finitely generated abelian groups are finitely generated. -/
theorem Subgroup.FG.of_le {Γ H : Subgroup G} (hΓ : Γ.FG) (hH : H ≤ Γ) : H.FG := by
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr hΓ
  have : Group.FG (H.subgroupOf Γ) :=
    (Group.fg_iff_subgroup_fg _).mpr (subgroup_fg_of_fg Γ (H.subgroupOf Γ))
  have : Group.FG H :=
    Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe hH).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hH).surjective
  exact (Group.fg_iff_subgroup_fg H).mp this

/-- Pulling back a finitely generated subgroup along an injective homomorphism. -/
theorem Subgroup.FG.comap_of_injective {G' : Type} [CommGroup G'] (f : G' →* G)
    (hf : Function.Injective f) {Γ : Subgroup G} (hΓ : Γ.FG) : (Γ.comap f).FG := by
  have hle : (Γ.comap f).map f ≤ Γ := Subgroup.map_comap_le f Γ
  have : Group.FG ((Γ.comap f).map f) := (Group.fg_iff_subgroup_fg _).mpr (Subgroup.FG.of_le hΓ hle)
  let e := Subgroup.equivMapOfInjective (Γ.comap f) f hf
  have : Group.FG (Γ.comap f) :=
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  exact (Group.fg_iff_subgroup_fg _).mp this

/-- The torsion of a finitely generated abelian group is killed by some `e ≥ 1`. -/
theorem Subgroup.FG.exists_torsion_exp {Γ : Subgroup G} (hΓ : Γ.FG) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ g ∈ Γ, IsOfFinOrder g → g ^ e = 1 := by
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr hΓ
  set T := CommGroup.torsion Γ
  have : Group.FG T := (Group.fg_iff_subgroup_fg T).mpr (subgroup_fg_of_fg Γ T)
  have : Finite T := CommGroup.finite_of_fg_isMulTorsion T (by
    intro x
    rw [← orderOf_pos_iff, ← Subgroup.orderOf_coe]
    exact orderOf_pos_iff.mpr x.2)
  refine ⟨Nat.card T, Nat.card_pos, fun g hg hfin => ?_⟩
  have hmem : (⟨g, hg⟩ : Γ) ∈ T := by
    show IsOfFinOrder (⟨g, hg⟩ : Γ)
    rw [← orderOf_pos_iff, ← Subgroup.orderOf_coe]
    exact hfin.orderOf_pos
  have h1 := pow_card_eq_one' (G := T) (x := ⟨⟨g, hg⟩, hmem⟩)
  have h2 := congrArg (fun x : T => ((x : Γ) : G)) h1
  simp only [SubgroupClass.coe_pow, OneMemClass.coe_one] at h2
  exact h2

/-- If `γ^N ∈ Γ₁` for all `γ ∈ Γ` (with `Γ` finitely generated), finitely many cosets of `Γ₁`
cover `Γ`. -/
theorem Subgroup.FG.exists_finite_reps {Γ Γ₁ : Subgroup G} (hΓ : Γ.FG) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ γ ∈ Γ, γ ^ N ∈ Γ₁) :
    ∃ R : Finset G, (∀ g ∈ R, g ∈ Γ) ∧ ∀ γ ∈ Γ, ∃ g ∈ R, ∃ γ₁ ∈ Γ₁, γ = g * γ₁ := by
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr hΓ
  set Q := Γ ⧸ Γ₁.subgroupOf Γ
  have : Group.FG Q := QuotientGroup.fg _
  have htor : IsMulTorsion Q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      simpa using h x x.2
  have : Finite Q := CommGroup.finite_of_fg_isMulTorsion Q htor
  have := Fintype.ofFinite Q
  classical
  refine ⟨Finset.univ.image (fun q : Q => ((q.out : Γ) : G)), ?_, ?_⟩
  · intro g hg
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hg
    exact (q.out : Γ).2
  · intro γ hγ
    refine ⟨(((⟨γ, hγ⟩ : Γ) : Q).out : G), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (Γ₁.subgroupOf Γ) ⟨γ, hγ⟩
    refine ⟨((k⁻¹ : Γ₁.subgroupOf Γ) : G), ?_, ?_⟩
    · exact (Subgroup.mem_subgroupOf).mp (k⁻¹).2
    · rw [hk]; simp

/-- Elements of infinite order of a finitely generated abelian group are detected by
homomorphisms to `ℤ`. -/
theorem Subgroup.FG.exists_hom_ne_one {Γ : Subgroup G} (hΓ : Γ.FG) {g : G} (hg : g ∈ Γ)
    (hinf : ¬ IsOfFinOrder g) : ∃ π : Γ →* Multiplicative ℤ, π ⟨g, hg⟩ ≠ 1 := by
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr hΓ
  have : Module.Finite ℤ (Additive Γ) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  set T := Submodule.torsion ℤ (Additive Γ)
  have : Module.Free ℤ (Additive Γ ⧸ T) := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ (Additive Γ ⧸ T)
  set x : Additive Γ := Additive.ofMul ⟨g, hg⟩
  have hx : T.mkQ x ≠ 0 := by
    intro h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff] at h0
    obtain ⟨⟨a, ha⟩, hax⟩ := h0
    apply hinf
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    have h1 : (⟨g, hg⟩ : Γ) ^ a = 1 := by
      have : a • x = 0 := hax
      exact this
    have h2 : g ^ a = 1 := by
      have := congrArg Subtype.val h1
      simpa using this
    exact isOfFinOrder_iff_zpow_eq_one.mpr ⟨a, ha0, h2⟩
  have hr : b.repr (T.mkQ x) ≠ 0 := by
    simpa using hx
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hr
  let φ : Additive Γ →ₗ[ℤ] ℤ := (b.coord i).comp T.mkQ
  refine ⟨{ toFun := fun y => Multiplicative.ofAdd (φ (Additive.ofMul y))
            map_one' := by simp
            map_mul' := fun y z => by simp [ofAdd_add] }, ?_⟩
  change Multiplicative.ofAdd (φ x) ≠ 1
  rw [Ne, ofAdd_eq_one]
  simpa [φ] using hi

end MazowieckiPuchSmertnig2502
