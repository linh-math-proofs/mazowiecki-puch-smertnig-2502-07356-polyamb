module

public import RefineSeq
public import BlockBound

/-!
# RefineSpan: the subspaces `W(m)` span `U` (Lemma 4.8, step (ii))

With `Π_a` the eigenprojections of the steady `A ∈ T` and `B ∈ T`, put
`B(i) = Π_{i_ℓ} B Π_{i_{ℓ-1}} ⋯ B Π_{i_0}` (a `blockProd` with the indices read backwards).
By Lemma 4.7 (`CornerSetting.ncard_blockProd_ne_zero_le`) the number of nonzero `B(i)`,
`i ∈ [q]^{ℓ+1}`, is bounded; it is non-decreasing in `ℓ` since `∑_a B(i, a) = B B(i) ≠ 0`, so it
is eventually constant and from some `ℓ_0` on every nonzero `B(i)` has a unique nonzero
extension.  Iterating gives `B(i) U ⊆ W(m)` for an infinite sequence `m`, and
`U = B^{ℓ_0} U ⊆ ∑_i B(i) U`.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]
  {Γ : Subgroup Ωˣ} {T : Set (Module.End Ω U)}

namespace RefineSpanAux

variable {q : ℕ} (P : Fin q → Module.End Ω U) (B : Module.End Ω U)

/-- `Y ℓ j = Π_{j_0} B Π_{j_1} ⋯ B Π_{j_ℓ}`; `j 0` is the index applied last. -/
private def Y (ℓ : ℕ) (j : Fin (ℓ + 1) → Fin q) : Module.End Ω U :=
  blockProd P (fun _ : Fin ℓ => B) j

private lemma Y_zero (j : Fin 1 → Fin q) : Y P B 0 j = P (j 0) := by
  simp [Y, blockProd]

private lemma Y_cons (ℓ : ℕ) (a : Fin q) (j : Fin (ℓ + 1) → Fin q) :
    Y P B (ℓ + 1) (Fin.cons a j) = P a * B * Y P B ℓ j := by
  simp only [Y, blockProd, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
  simp only [mul_assoc]

private lemma Y_eq_cons_tail (ℓ : ℕ) (j : Fin (ℓ + 2) → Fin q) :
    Y P B (ℓ + 1) j = P (j 0) * B * Y P B ℓ (Fin.tail j) := by
  conv_lhs => rw [← Fin.cons_self_tail j]
  exact Y_cons P B ℓ (j 0) (Fin.tail j)

private lemma range_Y_le (ℓ : ℕ) (j : Fin (ℓ + 1) → Fin q) :
    LinearMap.range (Y P B ℓ j) ≤ LinearMap.range (P (j 0)) := by
  rintro _ ⟨w, rfl⟩
  simp only [Y, blockProd, mul_apply_eq_comp]
  exact ⟨_, rfl⟩

private lemma sum_cons (hP : ∑ a, P a = 1) (ℓ : ℕ) (j : Fin (ℓ + 1) → Fin q) :
    ∑ a, Y P B (ℓ + 1) (Fin.cons a j) = B * Y P B ℓ j := by
  simp only [Y_cons, ← Finset.sum_mul, hP, one_mul]

private lemma sum_Y (hP : ∑ a, P a = 1) (ℓ : ℕ) : ∑ j, Y P B ℓ j = B ^ ℓ := by
  induction ℓ with
  | zero =>
    simp only [Y_zero, pow_zero]
    rw [← hP]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q)) _ _ (fun _ => rfl)
  | succ ℓ ih =>
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin q) (fun x => Y P B (ℓ + 1)
      (Fin.cons x.1 x.2)) _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Y_cons, ← Finset.mul_sum, ih, ← Finset.sum_mul, hP, one_mul, pow_succ']

open Classical in
/-- The set of nonzero `Y ℓ j`. -/
private noncomputable def S (ℓ : ℕ) : Finset (Fin (ℓ + 1) → Fin q) :=
  Finset.univ.filter fun j => Y P B ℓ j ≠ 0

variable {P B}

private lemma mul_ne_zero_of_inj (hB : Function.Injective B) {X : Module.End Ω U} (hX : X ≠ 0) :
    B * X ≠ 0 := by
  intro h
  apply hX
  ext v
  have := LinearMap.congr_fun h v
  simp only [mul_apply_eq_comp, LinearMap.zero_apply] at this ⊢
  exact hB (by rw [this, map_zero])

private lemma exists_ext (hP : ∑ a, P a = 1) (hB : Function.Injective B) {ℓ : ℕ}
    {j : Fin (ℓ + 1) → Fin q} (hj : Y P B ℓ j ≠ 0) : ∃ a, Y P B (ℓ + 1) (Fin.cons a j) ≠ 0 := by
  have h := mul_ne_zero_of_inj hB hj
  rw [← sum_cons P B hP] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, ha⟩

private lemma mapsTo_tail (ℓ : ℕ) :
    Set.MapsTo (Fin.tail : (Fin (ℓ + 2) → Fin q) → _) (S P B (ℓ + 1)) (S P B ℓ) := by
  intro j hj
  simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
  intro h
  rw [Y_eq_cons_tail, h, mul_zero] at hj
  exact hj rfl

private lemma surjOn_tail (hP : ∑ a, P a = 1) (hB : Function.Injective B) (ℓ : ℕ) :
    Set.SurjOn (Fin.tail : (Fin (ℓ + 2) → Fin q) → _) (S P B (ℓ + 1)) (S P B ℓ) := by
  intro j hj
  simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
  obtain ⟨a, ha⟩ := exists_ext hP hB hj
  exact ⟨Fin.cons a j, by simpa [S] using ha, Fin.tail_cons _ _⟩

private lemma card_mono (hP : ∑ a, P a = 1) (hB : Function.Injective B) (ℓ : ℕ) :
    (S P B ℓ).card ≤ (S P B (ℓ + 1)).card :=
  Finset.card_le_card_of_surjOn _ (surjOn_tail hP hB ℓ)

/-- Once the counts are stable, nonzero extensions are unique. -/
private lemma ext_unique {ℓ : ℕ} (hc : (S P B (ℓ + 1)).card ≤ (S P B ℓ).card)
    (hP : ∑ a, P a = 1) (hB : Function.Injective B) {j : Fin (ℓ + 1) → Fin q} {a b : Fin q}
    (ha : Y P B (ℓ + 1) (Fin.cons a j) ≠ 0) (hb : Y P B (ℓ + 1) (Fin.cons b j) ≠ 0) : a = b := by
  have hinj := Finset.injOn_of_surjOn_of_card_le _ (mapsTo_tail ℓ) (surjOn_tail hP hB ℓ) hc
  have := hinj (by simpa [S] using ha) (by simpa [S] using hb)
    (by simp only [Fin.tail_cons])
  simpa using congr_fun this 0

private lemma step {ℓ : ℕ} (hc : (S P B (ℓ + 1)).card ≤ (S P B ℓ).card)
    (hP : ∑ a, P a = 1) (hB : Function.Injective B) {j : Fin (ℓ + 1) → Fin q}
    (hj : Y P B ℓ j ≠ 0) :
    ∃ a, B * Y P B ℓ j = Y P B (ℓ + 1) (Fin.cons a j) ∧ Y P B (ℓ + 1) (Fin.cons a j) ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_ext hP hB hj
  refine ⟨a, ?_, ha⟩
  rw [← sum_cons P B hP]
  refine Finset.sum_eq_single a (fun b _ hba => ?_) (by simp)
  by_contra hb
  exact hba (ext_unique hc hP hB hb ha)

/-- The counts `#S ℓ` are eventually constant. -/
private lemma eventually_const (hP : ∑ a, P a = 1) (hB : Function.Injective B) {C : ℕ}
    (hC : ∀ ℓ, (S P B ℓ).card ≤ C) :
    ∃ ℓ₀, ∀ ℓ, ℓ₀ ≤ ℓ → (S P B (ℓ + 1)).card ≤ (S P B ℓ).card := by
  set N : ℕ → ℕ := fun ℓ => (S P B ℓ).card with hN
  have hmono : Monotone N := monotone_nat_of_le_succ (card_mono hP hB)
  have hbdd : BddAbove (Set.range N) := ⟨C, by rintro _ ⟨ℓ, rfl⟩; exact hC ℓ⟩
  obtain ⟨ℓ₀, hℓ₀⟩ := Nat.sSup_mem (Set.range_nonempty N) hbdd
  refine ⟨ℓ₀, fun ℓ hℓ => ?_⟩
  have h1 : N (ℓ + 1) ≤ N ℓ₀ := hℓ₀ ▸ le_csSup hbdd ⟨ℓ + 1, rfl⟩
  exact h1.trans (hmono hℓ)

/-- The chain of unique nonzero extensions starting from `j₀ ∈ S ℓ₀`. -/
private noncomputable def chain (ℓ₀ : ℕ) (j₀ : Fin (ℓ₀ + 1) → Fin q) :
    (t : ℕ) → Fin (ℓ₀ + t + 1) → Fin q
  | 0 => j₀
  | t + 1 => by
    classical
    exact Fin.cons
      (if h : ∃ a, Y P B (ℓ₀ + t + 1) (Fin.cons a (chain ℓ₀ j₀ t)) ≠ 0 then h.choose
        else chain ℓ₀ j₀ t 0) (chain ℓ₀ j₀ t)

private lemma chain_spec {ℓ₀ : ℕ}
    (hc : ∀ ℓ, ℓ₀ ≤ ℓ → (S P B (ℓ + 1)).card ≤ (S P B ℓ).card)
    (hP : ∑ a, P a = 1) (hB : Function.Injective B) {j₀ : Fin (ℓ₀ + 1) → Fin q}
    (hj₀ : Y P B ℓ₀ j₀ ≠ 0) (t : ℕ) :
    Y P B (ℓ₀ + t) (chain (P := P) (B := B) ℓ₀ j₀ t) = B ^ t * Y P B ℓ₀ j₀ := by
  induction t with
  | zero => simp [chain]
  | succ t ih =>
    have hne : Y P B (ℓ₀ + t) (chain (P := P) (B := B) ℓ₀ j₀ t) ≠ 0 := by
      rw [ih]
      clear ih
      induction t with
      | zero => simpa using hj₀
      | succ t iht => rw [pow_succ', mul_assoc]; exact mul_ne_zero_of_inj hB iht
    obtain ⟨a, ha, ha0⟩ := step (hc _ (Nat.le_add_right _ _)) hP hB hne
    have hex : ∃ a, Y P B (ℓ₀ + t + 1) (Fin.cons a (chain (P := P) (B := B) ℓ₀ j₀ t)) ≠ 0 :=
      ⟨a, ha0⟩
    have hch : chain (P := P) (B := B) ℓ₀ j₀ (t + 1) =
        Fin.cons hex.choose (chain (P := P) (B := B) ℓ₀ j₀ t) := by
      simp only [chain, hex, dite_true]
    have hcho := hex.choose_spec
    have := ext_unique (hc _ (Nat.le_add_right _ _)) hP hB hcho ha0
    rw [pow_succ', mul_assoc, ← ih, ha, ← this, ← hch]
    rfl

end RefineSpanAux

open RefineSpanAux in
/-- **Lemma 4.8, step (ii).** -/
theorem CornerSetting.iSup_seqSpace_eq_top (hUE : UnitEquationChar0)
    (hDM : DerksenMasserCharP) (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {A : Module.End Ω U} (hA : A ∈ T) (hAs : IsSteady A)
    (sd : SpectralData A) {B : Module.End Ω U} (hB : B ∈ T) :
    ⨆ m : ℕ → Fin sd.q, seqSpace (fun a => Module.End.eigenspace A (sd.eig a)) B m = ⊤ := by
  classical
  set E : Fin sd.q → Submodule Ω U := fun a => Module.End.eigenspace A (sd.eig a)
  have hBu : Function.Bijective B := (Module.End.isUnit_iff B).1 (hT.isUnit B hB)
  have hC : ∀ ℓ, (S sd.proj B ℓ).card ≤ Module.finrank Ω U ^ 3 := by
    intro ℓ
    have h := hT.ncard_blockProd_ne_zero_le hUE hDM hRad hA hAs sd (fun _ : Fin ℓ => B)
      (fun _ => hB)
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h
    exact h
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_const sd.proj_sum hBu.1 hC
  -- every `range (Y ℓ₀ j)` lies in some `W(m)`
  have hrange : ∀ j : Fin (ℓ₀ + 1) → Fin sd.q, ∃ m : ℕ → Fin sd.q,
      LinearMap.range (Y sd.proj B ℓ₀ j) ≤ seqSpace E B m := by
    intro j
    by_cases hj : Y sd.proj B ℓ₀ j = 0
    · exact ⟨fun _ => j 0, by rw [hj, LinearMap.range_zero]; exact bot_le⟩
    refine ⟨fun t => chain (P := sd.proj) (B := B) ℓ₀ j t 0, ?_⟩
    rintro _ ⟨w, rfl⟩
    simp only [seqSpace, Submodule.mem_iInf, Submodule.mem_comap]
    intro t
    have h := chain_spec hℓ₀ sd.proj_sum hBu.1 hj t
    have : (B ^ t) (Y sd.proj B ℓ₀ j w) = Y sd.proj B (ℓ₀ + t) (chain (P := sd.proj) (B := B) ℓ₀ j t) w := by
      rw [h, mul_apply_eq_comp]
    rw [this]
    show _ ∈ Module.End.eigenspace A (sd.eig _)
    rw [← sd.range_proj]
    exact range_Y_le _ _ _ _ ⟨w, rfl⟩
  choose m hm using hrange
  rw [eq_top_iff]
  intro v _
  obtain ⟨w, rfl⟩ := ((Module.End.isUnit_iff _).1 ((hT.isUnit B hB).pow ℓ₀)).2 v
  rw [← sum_Y sd.proj B sd.proj_sum ℓ₀, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.mem_iSup_of_mem (m j) (hm j ⟨w, rfl⟩)

end MazowieckiPuchSmertnig2502
