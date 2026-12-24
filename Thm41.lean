module

public import Separating
public import BurnsideFinite
public import Steady

/-!
# Thm41: Theorem 4.1 (the structure of the corner semigroup)

**Theorem 4.1.** Under `CornerSetting Γ T` (over an algebraically closed field `Ω`, `U ≠ 0`
finite-dimensional), there are a decomposition `U = V_1 ⊕ ⋯ ⊕ V_s` into nonzero subspaces and
finitely many `A_1, …, A_t ∈ T` such that every `X ∈ T` is `X = A_τ d` with `d` acting on each
`V_j` as multiplication by an element `δ_j ∈ Γ`; i.e. `X v = δ_j • A_τ v` for `v ∈ V_j`.

Proof (§4.6): with `V_j` from Lemma 4.10 (`CornerSetting.exists_separating_decomposition`) and
`ω` from Lemma 4.6(a), let `Mon` be the group of maps permuting the `V_j` and `Δ` those acting by
scalars on each `V_j`.  Step 1: the image of `T` in `Mon/Δ` is a subgroup of exponent dividing
`ω`, so `𝒢 = TΔ` is a group with `g^ω ∈ Δ`.  Step 2: `[𝒢 : Δ] < ∞` by Lemma 4.11
(`finite_mod_scalars`) applied on each `V_j` to the stabiliser `H_j`, which spans `End(V_j)`.
Step 3: choose coset representatives `A_τ ∈ T`; for `X = A_τ d`, `δ_j(d)` is a quotient of
eigenvalues of `A_τ^{ω-1} X, A_τ^ω ∈ T ∩ Δ`, hence lies in `Γ`.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

open Module

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]
  {Γ : Subgroup Ωˣ} {T : Set (Module.End Ω U)}

set_option linter.deprecated false

/-! ## Elementary facts about `T` -/

private lemma pow_mem' (hT : CornerSetting Γ T) {A : Module.End Ω U} (hA : A ∈ T) :
    ∀ n, 1 ≤ n → A ^ n ∈ T := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa using hA
    · rw [pow_succ]; exact hT.mul_mem _ (ih hn') _ hA

private lemma inj_of_mem (hT : CornerSetting Γ T) {A : Module.End Ω U} (hA : A ∈ T) :
    Function.Injective A :=
  ((Module.End.isUnit_iff A).1 (hT.isUnit A hA)).1

/-- A scalar by which an element of `T` acts on a nonzero subspace is an eigenvalue, hence in
`Γ` by (T2). -/
private lemma gamma_of_scalar (hT : CornerSetting Γ T) {X : Module.End Ω U} (hX : X ∈ T)
    {W : Submodule Ω U} (hW : W ≠ ⊥) {c : Ω} (h : ∀ v ∈ W, X v = c • v) :
    ∃ γ ∈ Γ, (γ : Ω) = c := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  exact hT.eig_mem X hX c (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (h v hv), hv0⟩)

private lemma ne_zero_of_scalar (hT : CornerSetting Γ T) {X : Module.End Ω U} (hX : X ∈ T)
    {W : Submodule Ω U} (hW : W ≠ ⊥) {c : Ω} (h : ∀ v ∈ W, X v = c • v) : c ≠ 0 := by
  rintro rfl
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  exact hv0 (inj_of_mem hT hX (by rw [h v hv, zero_smul, map_zero]))

private lemma pow_mapsTo {Y : Module.End Ω U} {W : Submodule Ω U} (hY : ∀ v ∈ W, Y v ∈ W) :
    ∀ n : ℕ, ∀ v ∈ W, (Y ^ n) v ∈ W := by
  intro n
  induction n with
  | zero => intro v hv; simpa using hv
  | succ n ih => intro v hv; rw [pow_succ', Module.End.mul_apply]; exact hY _ (ih v hv)

private lemma restrict_pow_apply {Y : Module.End Ω U} {W : Submodule Ω U}
    (hY : ∀ v ∈ W, Y v ∈ W) (n : ℕ) (x : W) :
    (((Y.restrict hY : Module.End Ω W) ^ n) x : U) = (Y ^ n) (x : U) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_apply]
    change Y _ = _
    rw [ih, pow_succ', Module.End.mul_apply]

/-! ## The decomposition `V_1 ⊕ ⋯ ⊕ V_s` -/

section Decomp

variable {s : ℕ} {V : Fin s → Submodule Ω U}

private lemma eq_of_le (hV : DirectSum.IsInternal V) (hne : ∀ j, V j ≠ ⊥) {a b : Fin s}
    (h : V a ≤ V b) : a = b := by
  by_contra hab
  exact hne a (disjoint_self.1 ((hV.submodule_iSupIndep.pairwiseDisjoint hab).mono_right h))

/-- If `B ∈ T` maps `V_j` onto `V_{σ j}`, then `B^{ω-1}` maps `V_{σ j}` into `V_j`
(because `B^ω` is scalar on each `V_j`). -/
private lemma back_maps (hT : CornerSetting Γ T) {ω : ℕ} (hω : 2 ≤ ω)
    (hωT : ∀ A ∈ T, IsSteady (A ^ ω)) (hV : DirectSum.IsInternal V) (hne : ∀ j, V j ≠ ⊥)
    (P1 : ∀ B ∈ T, IsSteady B → ∀ j, ∃ c : Ω, ∀ v ∈ V j, B v = c • v)
    (P2 : ∀ B ∈ T, ∃ σ : Equiv.Perm (Fin s), ∀ j, (V j).map B = V (σ j))
    {B : Module.End Ω U} (hB : B ∈ T) {σ : Equiv.Perm (Fin s)}
    (hσ : ∀ j, (V j).map B = V (σ j)) (j : Fin s) :
    ∀ w ∈ V (σ j), (B ^ (ω - 1)) w ∈ V j := by
  obtain ⟨τ, hτ⟩ := P2 _ (pow_mem' hT hB (ω - 1) (by omega))
  obtain ⟨e, he⟩ := P1 _ (pow_mem' hT hB ω (by omega)) (hωT B hB) j
  have hle : V (τ (σ j)) ≤ V j := by
    rw [← hτ, ← hσ]
    intro x hx
    rw [Submodule.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Submodule.mem_map] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    have : (B ^ (ω - 1)) (B v) = (B ^ ω) v := by
      rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ ω)]
    rw [this, he v hv]
    exact (V j).smul_mem e hv
  have heq := eq_of_le hV hne hle
  intro w hw
  have h2 : (B ^ (ω - 1)) w ∈ (V (σ j)).map (B ^ (ω - 1)) := Submodule.mem_map_of_mem hw
  rwa [hτ, heq] at h2

/-- **Step 3.** If `X, a ∈ T` and `X = c • a` on `V_j`, then `c ∈ Γ`: `c` is the quotient of the
scalars of `a^{ω-1} X` and `a^ω` on `V_j`, both eigenvalues of elements of `T`. -/
private lemma step3 (hT : CornerSetting Γ T) {ω : ℕ} (hω : 2 ≤ ω)
    (hωT : ∀ A ∈ T, IsSteady (A ^ ω)) (hne : ∀ j, V j ≠ ⊥)
    (P1 : ∀ B ∈ T, IsSteady B → ∀ j, ∃ c : Ω, ∀ v ∈ V j, B v = c • v)
    {X a : Module.End Ω U} (hX : X ∈ T) (ha : a ∈ T) {j : Fin s} {c : Ω}
    (h : ∀ v ∈ V j, X v = c • a v) : ∃ γ ∈ Γ, (γ : Ω) = c := by
  obtain ⟨e, he⟩ := P1 _ (pow_mem' hT ha ω (by omega)) (hωT a ha) j
  have h1 : ∀ v ∈ V j, (a ^ (ω - 1) * X) v = (c * e) • v := by
    intro v hv
    rw [Module.End.mul_apply, h v hv, map_smul, ← Module.End.mul_apply, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ ω), he v hv, smul_smul]
  obtain ⟨γ1, hγ1, hγ1e⟩ :=
    gamma_of_scalar hT (hT.mul_mem _ (pow_mem' hT ha _ (by omega)) _ hX) (hne j) h1
  obtain ⟨γ2, hγ2, hγ2e⟩ := gamma_of_scalar hT (pow_mem' hT ha ω (by omega)) (hne j) he
  refine ⟨γ1 * γ2⁻¹, Γ.mul_mem hγ1 (Γ.inv_mem hγ2), ?_⟩
  have h0 : (γ2 : Ω) ≠ 0 := γ2.ne_zero
  rw [Units.val_mul, hγ1e, Units.val_inv_eq_inv_val, hγ2e]
  rw [hγ2e] at h0
  field_simp

/-- **Step 2 on one block.** The restrictions to `V_j` of the elements of `T` stabilising `V_j`
are, up to scalars, among finitely many maps (Lemma 4.11 applied to the group they generate
together with the scalars, which spans `End(V_j)` by the projection argument). -/
private lemma burnside_step [IsAlgClosed Ω] [FiniteDimensional Ω U] [Nontrivial U]
    (hT : CornerSetting Γ T) {ω : ℕ} (hω : 2 ≤ ω)
    (hωT : ∀ A ∈ T, IsSteady (A ^ ω)) (hV : DirectSum.IsInternal V) (hne : ∀ j, V j ≠ ⊥)
    (P1 : ∀ B ∈ T, IsSteady B → ∀ j, ∃ c : Ω, ∀ v ∈ V j, B v = c • v)
    (P2 : ∀ B ∈ T, ∃ σ : Equiv.Perm (Fin s), ∀ j, (V j).map B = V (σ j)) (j : Fin s) :
    ∃ F : Finset (Module.End Ω (V j)), ∀ Y ∈ T, ∀ hY : (∀ v ∈ V j, Y v ∈ V j),
      ∃ f ∈ F, ∃ c : Ω, ∀ v (hv : v ∈ V j), Y v = c • (f ⟨v, hv⟩ : U) := by
  classical
  have : Nontrivial (V j) := Submodule.nontrivial_iff_ne_bot.2 (hne j)
  have hunit : ∀ Y ∈ T, ∀ hY : (∀ v ∈ V j, Y v ∈ V j),
      IsUnit (Y.restrict hY : Module.End Ω (V j)) := by
    intro Y hYT hY
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : Y (x : U) = 0 := by
      have := congrArg Subtype.val hx
      simpa [LinearMap.restrict_apply] using this
    exact Subtype.ext (inj_of_mem hT hYT (h0.trans (map_zero Y).symm))
  have hrestr_apply : ∀ (Y : Module.End Ω U) (hY : ∀ v ∈ V j, Y v ∈ V j) (x : V j),
      ((Y.restrict hY x : V j) : U) = Y x := fun _ _ _ => rfl
  -- the scalar of `Y^ω` on `V j`
  have hpowsc : ∀ Y ∈ T, ∃ e : Ω, e ≠ 0 ∧ ∀ v ∈ V j, (Y ^ ω) v = e • v := by
    intro Y hYT
    obtain ⟨e, he⟩ := P1 _ (pow_mem' hT hYT ω (by omega)) (hωT Y hYT) j
    exact ⟨e, ne_zero_of_scalar hT (pow_mem' hT hYT ω (by omega)) (hne j) he, he⟩
  let H : Subgroup (Module.End Ω (V j))ˣ :=
    { carrier := {u | ∃ Y ∈ T, ∃ hY : (∀ v ∈ V j, Y v ∈ V j), ∃ c : Ω,
        (u : Module.End Ω (V j)) = c • Y.restrict hY}
      mul_mem' := by
        rintro a b ⟨Y1, h1T, h1, c1, e1⟩ ⟨Y2, h2T, h2, c2, e2⟩
        refine ⟨Y1 * Y2, hT.mul_mem _ h1T _ h2T, fun v hv => h1 _ (h2 v hv), c1 * c2, ?_⟩
        rw [Units.val_mul, e1, e2]
        refine LinearMap.ext fun x => Subtype.ext ?_
        simp [LinearMap.restrict_apply, smul_smul, mul_comm]
      one_mem' := by
        have hTne : T.Nonempty := by
          by_contra h
          rw [Set.not_nonempty_iff_eq_empty] at h
          have := hT.span_eq_top
          rw [h, Submodule.span_empty] at this
          exact bot_ne_top this
        obtain ⟨A, hA⟩ := hTne
        obtain ⟨e, he0, he⟩ := hpowsc A hA
        have hm : ∀ v ∈ V j, (A ^ ω) v ∈ V j := fun v hv => by
          rw [he v hv]; exact (V j).smul_mem e hv
        refine ⟨A ^ ω, pow_mem' hT hA ω (by omega), hm, e⁻¹, ?_⟩
        refine LinearMap.ext fun x => Subtype.ext ?_
        simp [LinearMap.restrict_apply, he x x.2, smul_smul, inv_mul_cancel₀ he0]
      inv_mem' := by
        rintro u ⟨Y, hYT, hY, c, hc⟩
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [zero_smul] at hc
          exact u.ne_zero hc
        obtain ⟨e, he0, he⟩ := hpowsc Y hYT
        have hm := pow_mapsTo hY (ω - 1)
        refine ⟨Y ^ (ω - 1), pow_mem' hT hYT _ (by omega), hm, (c * e)⁻¹, ?_⟩
        apply Units.inv_eq_of_mul_eq_one_right
        rw [hc]
        refine LinearMap.ext fun x => Subtype.ext ?_
        have hYY : Y ((Y ^ (ω - 1)) (x : U)) = (Y ^ ω) x := by
          rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ω)]
        simp only [Module.End.mul_apply, LinearMap.smul_apply, Submodule.coe_smul,
          hrestr_apply, map_smul, hYY, he x x.2, smul_smul, Module.End.one_apply]
        rw [show (c * e)⁻¹ * c * e = 1 by field_simp, one_smul] }
  -- spanning
  have hspan : Submodule.span Ω {x | ∃ h ∈ H, (h : Module.End Ω (V j)) = x} = ⊤ := by
    let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV
    let pr : U →ₗ[Ω] V j :=
      DirectSum.component Ω (Fin s) (fun i => V i) j ∘ₗ e.symm.toLinearMap
    have hsymm : ∀ i (w : U) (hw : w ∈ V i),
        e.symm w = DirectSum.lof Ω (Fin s) (fun i => V i) i ⟨w, hw⟩ := by
      intro i w hw
      rw [e.symm_apply_eq]
      change w = DirectSum.coeLinearMap V (DirectSum.lof Ω (Fin s) (fun i => V i) i ⟨w, hw⟩)
      rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
    have hprself : ∀ (w : U) (hw : w ∈ V j), pr w = ⟨w, hw⟩ := by
      intro w hw
      simp only [pr, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm j w hw,
        DirectSum.component.lof_self]
    have hproff : ∀ i, i ≠ j → ∀ w ∈ V i, pr w = 0 := by
      intro i hij w hw
      simp only [pr, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm i w hw,
        DirectSum.component.of, dif_neg hij]
    let R : Module.End Ω U →ₗ[Ω] Module.End Ω (V j) :=
      { toFun := fun g => pr ∘ₗ g ∘ₗ (V j).subtype
        map_add' := fun f g => by ext; simp
        map_smul' := fun c f => by ext; simp }
    have hR : ∀ g, R g = pr ∘ₗ g ∘ₗ (V j).subtype := fun _ => rfl
    rw [eq_top_iff]
    intro φ _
    have hφ : φ = R ((V j).subtype ∘ₗ φ ∘ₗ pr) := by
      refine LinearMap.ext fun x => ?_
      simp [hR, hprself]
    have hmem : (V j).subtype ∘ₗ φ ∘ₗ pr ∈ Submodule.span Ω T := by
      rw [hT.span_eq_top]; exact Submodule.mem_top
    have h1 : φ ∈ Submodule.span Ω (R '' T) := by
      rw [Submodule.span_image, hφ]; exact Submodule.mem_map_of_mem hmem
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨σ, hσ⟩ := P2 X hX
    by_cases hσj : σ j = j
    · have hXm : ∀ v ∈ V j, X v ∈ V j := fun v hv => by
        have := Submodule.mem_map_of_mem (f := X) hv
        rwa [hσ j, hσj] at this
      have hRX : R X = X.restrict hXm := by
        refine LinearMap.ext fun x => ?_
        simp [hR, hprself _ (hXm x x.2), LinearMap.restrict_apply]
      rw [hRX]
      exact Submodule.subset_span ⟨(hunit X hX hXm).unit, ⟨X, hX, hXm, 1, by simp⟩, by simp⟩
    · have hRX : R X = 0 := by
        refine LinearMap.ext fun x => ?_
        have hx : X x ∈ V (σ j) := by
          rw [← hσ j]; exact Submodule.mem_map_of_mem x.2
        simp [hR, hproff _ hσj _ hx]
      rw [hRX]
      exact Submodule.zero_mem _
  have hpow : ∀ h ∈ H, ∃ c : Ω, (h : Module.End Ω (V j)) ^ ω = c • 1 := by
    rintro h ⟨Y, hYT, hY, c, hc⟩
    obtain ⟨e, -, he⟩ := hpowsc Y hYT
    refine ⟨c ^ ω * e, ?_⟩
    rw [hc, smul_pow]
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [LinearMap.smul_apply, Submodule.coe_smul, restrict_pow_apply, he x x.2,
      Module.End.one_apply, smul_smul]
  obtain ⟨F, hF⟩ := finite_mod_scalars H hspan (e := ω) (by omega) hpow
  refine ⟨F, fun Y hYT hY => ?_⟩
  obtain ⟨f, hf, c, hc⟩ := hF (hunit Y hYT hY).unit ⟨Y, hYT, hY, 1, by simp⟩
  refine ⟨f, hf, c, fun v hv => ?_⟩
  have := congrArg (fun g : Module.End Ω (V j) => ((g ⟨v, hv⟩ : V j) : U)) hc
  simpa [LinearMap.restrict_apply] using this

end Decomp

/-- **Theorem 4.1.** -/
theorem CornerSetting.structure (hUE : UnitEquationChar0) (hDM : DerksenMasserCharP)
    (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U] [Nontrivial U]
    (hT : CornerSetting Γ T) :
    ∃ (s : ℕ) (V : Fin s → Submodule Ω U), DirectSum.IsInternal V ∧ (∀ j, V j ≠ ⊥) ∧
      ∃ A : Finset (Module.End Ω U), (∀ a ∈ A, a ∈ T) ∧
        ∀ X ∈ T, ∃ a ∈ A, ∃ δ : Fin s → Ωˣ, (∀ j, δ j ∈ Γ) ∧
          ∀ j, ∀ v ∈ V j, X v = (δ j : Ω) • a v := by
  classical
  obtain ⟨ω, hω, hωT⟩ := hT.exists_steady_exponent hUE
  obtain ⟨s, V, hV, hne, P1, P2⟩ := hT.exists_separating_decomposition hUE hDM hRad hω hωT
  refine ⟨s, V, hV, hne, ?_⟩
  choose F hF using burnside_step hT hω hωT hV hne P1 P2
  have hB : ∀ σ : Equiv.Perm (Fin s), ∃ B : Module.End Ω U,
      (∃ X ∈ T, ∀ j, (V j).map X = V (σ j)) → B ∈ T ∧ ∀ j, (V j).map B = V (σ j) := by
    intro σ
    by_cases h : ∃ X ∈ T, ∀ j, (V j).map X = V (σ j)
    · obtain ⟨X, hX, hXσ⟩ := h; exact ⟨X, fun _ => ⟨hX, hXσ⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose B hBσ using hB
  have hex : ∀ X ∈ T, ∃ k : Equiv.Perm (Fin s) × (∀ j, Module.End Ω (V j)),
      (∀ j, (V j).map X = V (k.1 j)) ∧ (∀ j, k.2 j ∈ F j) ∧
      ∀ j, ∃ c : Ω, ∀ v (hv : v ∈ V j), (B k.1 ^ (ω - 1)) (X v) = c • (k.2 j ⟨v, hv⟩ : U) := by
    intro X hX
    obtain ⟨σ, hσ⟩ := P2 X hX
    obtain ⟨hBT, hBσ'⟩ := hBσ σ ⟨X, hX, hσ⟩
    have hYT : B σ ^ (ω - 1) * X ∈ T := hT.mul_mem _ (pow_mem' hT hBT _ (by omega)) _ hX
    have hYm : ∀ j, ∀ v ∈ V j, (B σ ^ (ω - 1) * X) v ∈ V j := fun j v hv =>
      back_maps hT hω hωT hV hne P1 P2 hBT hBσ' j (X v)
        (by rw [← hσ j]; exact Submodule.mem_map_of_mem hv)
    choose f hfF c hc using fun j => hF j _ hYT (hYm j)
    exact ⟨(σ, f), hσ, hfF, fun j => ⟨c j, fun v hv => hc j v hv⟩⟩
  choose! κ hκ using hex
  have hfin : (κ '' T).Finite := by
    apply (Set.finite_univ.prod (Set.Finite.pi
      (t := fun j => (F j : Set (Module.End Ω (V j)))) (fun j => (F j).finite_toSet))).subset
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨Set.mem_univ _, fun j _ => (hκ X hX).2.1 j⟩
  have hrep : ∀ k ∈ κ '' T, ∃ a ∈ T, κ a = k := by
    rintro _ ⟨X, hX, rfl⟩; exact ⟨X, hX, rfl⟩
  choose! rep hrepT hrepκ using hrep
  refine ⟨hfin.toFinset.image rep, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    exact hrepT k (hfin.mem_toFinset.1 hk)
  · intro X hX
    have hk : κ X ∈ κ '' T := ⟨X, hX, rfl⟩
    have haT : rep (κ X) ∈ T := hrepT _ hk
    have haκ : κ (rep (κ X)) = κ X := hrepκ _ hk
    refine ⟨rep (κ X), Finset.mem_image.2 ⟨κ X, hfin.mem_toFinset.2 hk, rfl⟩, ?_⟩
    have hrel : ∀ j, ∃ c : Ω, ∀ v ∈ V j, X v = c • rep (κ X) v := by
      intro j
      obtain ⟨hX1, -, hX3⟩ := hκ X hX
      obtain ⟨-, -, hA3⟩ := hκ _ haT
      rw [haκ] at hA3
      obtain ⟨c, hc⟩ := hX3 j
      obtain ⟨c', hc'⟩ := hA3 j
      have hBT := (hBσ _ ⟨X, hX, hX1⟩).1
      have hinj := inj_of_mem hT (pow_mem' hT hBT (ω - 1) (by omega))
      have hc'0 : c' ≠ 0 := by
        rintro rfl
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne j)
        apply hv0
        apply inj_of_mem hT haT
        apply hinj
        rw [hc' v hv, zero_smul, map_zero, map_zero]
      refine ⟨c / c', fun v hv => hinj ?_⟩
      rw [hc v hv, map_smul, hc' v hv, smul_smul, div_mul_cancel₀ _ hc'0]
    choose c hc using hrel
    have hγ : ∀ j, ∃ γ ∈ Γ, (γ : Ω) = c j := fun j => step3 hT hω hωT hne P1 hX haT (hc j)
    choose γ hγΓ hγc using hγ
    exact ⟨γ, hγΓ, fun j v hv => by rw [hγc j]; exact hc j v hv⟩

end MazowieckiPuchSmertnig2502
