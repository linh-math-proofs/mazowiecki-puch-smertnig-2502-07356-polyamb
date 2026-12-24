module

public import Basic
public import Defs4
public import UEFinite
public import VanishingSums

/-!
# NoLinearGrowth: Lemma 4.4

**Lemma 4.4.** Let `char F = 0`, `Λ ≤ Fˣ` finitely generated and `a_1, …, a_ν ∈ Fˣ`.  Then some
integer `n ≥ 1` is not of the form `a_1 y_1 + ⋯ + a_ν y_ν` with `y_v ∈ Λ ∪ {0}`.

Proof: enlarge `Λ` to contain `2`; if every `n` were representable, apply this to
`n_t = ∑_{c=1}^{ν+1} 2^{ct}`, split the vanishing sum `∑_c 2^{ct} - ∑_v a_v y_v^{(t)} = 0` into
non-degenerate blocks (`exists_nondeg_partition`); some block contains two powers of `2`, and by
pigeonhole one block shape and pair `c₁ < c₂` recur for infinitely many `t`, so the ratio
`2^{(c₂-c₁)t}` takes infinitely many values, contradicting [UE] (`finite_ratios_of_charZero`).

## Main declarations
* `exists_block_two_left` (private): the pigeonhole on non-degenerate blocks;
* `two_ratio_injective` (private): `t ↦ 2^{(c₁-c₂)t}` is injective in characteristic `0`;
* `exists_nat_not_sum`: Lemma 4.4.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

open Finset in
/-- Combinatorial core: a vanishing sum whose `ν+1` "left" terms are positive integers and with
at most `ν` further terms has a non-degenerate vanishing block of nonzero terms containing two
left indices. -/
private theorem exists_block_two_left {F : Type} [Field F] [CharZero F] {ν : ℕ}
    (term : Fin (ν + 1) ⊕ Fin ν → F) (k : Fin (ν + 1) → ℕ) (hk : ∀ c, 0 < k c)
    (hl : ∀ c, term (Sum.inl c) = (k c : F)) (hs : ∑ i, term i = 0) :
    ∃ B : Finset (Fin (ν + 1) ⊕ Fin ν), ∃ c₁ c₂ : Fin (ν + 1), c₁ ≠ c₂ ∧
      Sum.inl c₁ ∈ B ∧ Sum.inl c₂ ∈ B ∧ (∀ i ∈ B, term i ≠ 0) ∧ ∑ i ∈ B, term i = 0 ∧
      ∀ J ⊆ B, J.Nonempty → J ≠ B → ∑ i ∈ J, term i ≠ 0 := by
  classical
  set S : Finset (Fin (ν + 1) ⊕ Fin ν) := univ.filter (fun i => term i ≠ 0) with hSdef
  have hinlS : ∀ c, Sum.inl c ∈ S := fun c => by
    simp [hSdef, hl, (hk c).ne']
  have hsS : ∑ i : S, term i = 0 := by
    rw [Finset.sum_coe_sort S term, hSdef, Finset.sum_filter_ne_zero, hs]
  obtain ⟨P, hP⟩ := exists_nondeg_partition (fun i : S => term i) (fun i => (mem_filter.1 i.2).2) hsS
  let f : Fin (ν + 1) → Finset S := fun c => P.part ⟨Sum.inl c, hinlS c⟩
  let h : Fin ν → Finset S := fun v =>
    if hv : Sum.inr v ∈ S then P.part ⟨Sum.inr v, hv⟩ else ∅
  have hfmem : ∀ c, f c ∈ P.parts := fun c => P.part_mem.2 (mem_univ _)
  have hfself : ∀ c, (⟨Sum.inl c, hinlS c⟩ : S) ∈ f c := fun c => P.mem_part (mem_univ _)
  -- every block containing a left index contains a right index
  have hright : ∀ c, ∃ v : Fin ν, ∃ hv : Sum.inr v ∈ S, (⟨Sum.inr v, hv⟩ : S) ∈ f c := by
    intro c
    by_contra hno
    push Not at hno
    have hsum := (hP _ (hfmem c)).1
    apply (show (∑ i ∈ f c, term i.1) ≠ 0 from ?_) hsum
    have hcongr : ∑ i ∈ f c, term i.1 = ((∑ i ∈ f c, Sum.elim k (fun _ => 0) i.1 : ℕ) : F) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨i, hiS⟩ := i
      cases i with
      | inl c' => simp [hl]
      | inr v => exact absurd hi (hno v hiS)
    rw [hcongr, Nat.cast_ne_zero]
    refine Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (hk c) ?_)
    exact Finset.single_le_sum (f := fun i : S => Sum.elim k (fun _ => 0) i.1)
      (fun _ _ => Nat.zero_le _) (hfself c)
  have hmaps : Set.MapsTo f (univ : Finset (Fin (ν + 1))) (univ.image h) := by
    intro c _
    obtain ⟨v, hv, hvc⟩ := hright c
    refine mem_coe.2 (mem_image.2 ⟨v, mem_univ _, ?_⟩)
    simp only [h, hv, dite_true]
    exact P.part_eq_of_mem (hfmem c) hvc
  have hcard : (univ.image h).card < (univ : Finset (Fin (ν + 1))).card := by
    calc (univ.image h).card ≤ (univ : Finset (Fin ν)).card := card_image_le
      _ < _ := by simp
  obtain ⟨c₁, -, c₂, -, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨(f c₁).map (Function.Embedding.subtype _), c₁, c₂, hne, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_map.2 ⟨_, hfself c₁, rfl⟩
  · exact mem_map.2 ⟨_, heq ▸ hfself c₂, rfl⟩
  · intro i hi
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact (mem_filter.1 j.2).2
  · rw [sum_map]; exact (hP _ (hfmem c₁)).1
  · intro J hJ hJne hJB
    have hJS : ∀ i ∈ J, i ∈ S := fun i hi => by
      obtain ⟨j, -, rfl⟩ := mem_map.1 (hJ hi); exact j.2
    let J' : Finset S := (f c₁).filter (fun j => j.1 ∈ J)
    have hJ'map : J'.map (Function.Embedding.subtype _) = J := by
      ext i
      simp only [J', mem_map, mem_filter, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨j, ⟨-, hj⟩, rfl⟩; exact hj
      · intro hi
        obtain ⟨j, hj, rfl⟩ := mem_map.1 (hJ hi)
        exact ⟨j, ⟨hj, hi⟩, rfl⟩
    have := (hP _ (hfmem c₁)).2 J' (filter_subset _ _)
      (by rw [← map_nonempty (f := Function.Embedding.subtype _), hJ'map]; exact hJne)
      (by rintro hE; apply hJB; rw [← hJ'map, hE])
    rw [← hJ'map, sum_map]; exact this
    

/-- Powers of `2` in characteristic `0`: `t ↦ 2^{c₁ t} / 2^{c₂ t}` is injective for `c₁ ≠ c₂`. -/
private theorem two_ratio_injective {F : Type} [Field F] [CharZero F] (u : Fˣ)
    (hu : (u : F) = 2) {c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) :
    Function.Injective fun t : ℕ => u ^ (c₁ * t) / u ^ (c₂ * t) := by
  intro t s hts
  simp only at hts
  rw [div_eq_div_iff_mul_eq_mul, ← pow_add, ← pow_add] at hts
  have h2 := congrArg (fun w : Fˣ => (w : F)) hts
  simp only [Units.val_pow_eq_pow_val, hu] at h2
  have h3 : (2 : ℕ) ^ (c₁ * t + c₂ * s) = 2 ^ (c₁ * s + c₂ * t) := by
    exact_mod_cast h2
  have h4 := Nat.pow_right_injective (le_refl 2) h3
  have h5 : ((c₁ : ℤ) - c₂) * ((t : ℤ) - s) = 0 := by
    have : ((c₁ * t + c₂ * s : ℕ) : ℤ) = ((c₁ * s + c₂ * t : ℕ) : ℤ) := congrArg _ h4
    push_cast at this; linarith
  rcases mul_eq_zero.1 h5 with h | h
  · exact absurd (by omega) hne
  · omega

/-- **Lemma 4.4 (no linear growth).** -/
theorem exists_nat_not_sum (hUE : UnitEquationChar0) {F : Type} [Field F] [CharZero F]
    (Λ : Subgroup Fˣ) (hΛ : Λ.FG) {ν : ℕ} (a : Fin ν → Fˣ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ y : Fin ν → F, (∀ v, y v = 0 ∨ ∃ u ∈ Λ, (u : F) = y v) →
      (n : F) ≠ ∑ v, (a v : F) * y v := by
  classical
  by_contra hcon
  push Not at hcon
  -- enlarge `Λ` by `2`
  set u : Fˣ := Units.mk0 (2 : F) two_ne_zero with hudef
  have hu : (u : F) = 2 := rfl
  obtain ⟨S, hSΛ, hSfin⟩ := (Subgroup.fg_iff Λ).1 hΛ
  set Λ' : Subgroup Fˣ := Subgroup.closure (insert u S) with hΛ'
  have hΛ'fg : Λ'.FG := (Subgroup.fg_iff Λ').2 ⟨insert u S, rfl, hSfin.insert u⟩
  have hΛle : Λ ≤ Λ' := hSΛ ▸ Subgroup.closure_mono (Set.subset_insert u S)
  have huΛ : u ∈ Λ' := Subgroup.subset_closure (Set.mem_insert u S)
  -- the representations of `n_t = ∑_c 2^{c t}`
  have hrep : ∀ t : ℕ, ∃ y : Fin ν → F, (∀ v, y v = 0 ∨ ∃ w ∈ Λ, (w : F) = y v) ∧
      ((∑ c : Fin (ν + 1), 2 ^ ((c : ℕ) * t) : ℕ) : F) = ∑ v, (a v : F) * y v := by
    intro t
    refine hcon _ ?_
    calc 1 ≤ 2 ^ ((0 : Fin (ν + 1)) * t : ℕ) := Nat.one_le_two_pow
      _ ≤ _ := Finset.single_le_sum (f := fun c : Fin (ν + 1) => 2 ^ ((c : ℕ) * t))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  choose y hyΛ hysum using hrep
  let term : ℕ → Fin (ν + 1) ⊕ Fin ν → F := fun t =>
    Sum.elim (fun c => ((2 ^ ((c : ℕ) * t) : ℕ) : F)) (fun v => -((a v : F) * y t v))
  have hblock : ∀ t, ∃ B : Finset (Fin (ν + 1) ⊕ Fin ν), ∃ c₁ c₂ : Fin (ν + 1), c₁ ≠ c₂ ∧
      Sum.inl c₁ ∈ B ∧ Sum.inl c₂ ∈ B ∧ (∀ i ∈ B, term t i ≠ 0) ∧ ∑ i ∈ B, term t i = 0 ∧
      ∀ J ⊆ B, J.Nonempty → J ≠ B → ∑ i ∈ J, term t i ≠ 0 := by
    intro t
    refine exists_block_two_left (term t) (fun c => 2 ^ ((c : ℕ) * t)) (fun _ => by positivity)
      (fun _ => rfl) ?_
    rw [Fintype.sum_sum_type]
    simp only [term, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib]
    rw [← Nat.cast_sum, hysum t, add_neg_cancel]
  choose B c₁ c₂ hne hc₁ hc₂ hB0 hBs hBnd using hblock
  obtain ⟨⟨B₀, d₁, d₂⟩, hinf⟩ := Finite.exists_infinite_fiber (fun t => (B t, c₁ t, c₂ t))
  set T : Set ℕ := (fun t => (B t, c₁ t, c₂ t)) ⁻¹' {(B₀, d₁, d₂)} with hT
  have hTmem : ∀ t ∈ T, B t = B₀ ∧ c₁ t = d₁ ∧ c₂ t = d₂ := fun t ht => by
    simpa [hT] using ht
  have hTinf : T.Infinite := Set.infinite_coe_iff.1 hinf
  obtain ⟨t₀, ht₀⟩ := hTinf.nonempty
  obtain ⟨hB₀, hd₁, hd₂⟩ := hTmem t₀ ht₀
  have hdne : d₁ ≠ d₂ := hd₁ ▸ hd₂ ▸ hne t₀
  have hd₁B : Sum.inl d₁ ∈ B₀ := hB₀ ▸ hd₁ ▸ hc₁ t₀
  have hd₂B : Sum.inl d₂ ∈ B₀ := hB₀ ▸ hd₂ ▸ hc₂ t₀
  -- the fixed unit equation indexed by the block `B₀`
  let aB : B₀ → Fˣ := fun i => Sum.elim (fun _ => 1) (fun v => -a v) i.1
  let xB : ℕ → B₀ → Fˣ := fun t i => Sum.elim (fun c : Fin (ν + 1) => u ^ ((c : ℕ) * t))
    (fun v => if h : y t v = 0 then 1 else Units.mk0 (y t v) h) i.1
  have hterm : ∀ t ∈ T, ∀ i : B₀, (aB i : F) * (xB t i : F) = term t i.1 := by
    intro t ht ⟨i, hi⟩
    obtain ⟨hBt, -, -⟩ := hTmem t ht
    cases i with
    | inl c => simp [aB, xB, term, hu]
    | inr v =>
      have hy : y t v ≠ 0 := by
        intro h0; apply hB0 t (Sum.inr v) (hBt ▸ hi); simp [term, h0]
      simp [aB, xB, term, hy]
  have hsol : ∀ t ∈ T, IsNondegSol Λ' aB (xB t) := by
    intro t ht
    obtain ⟨hBt, -, -⟩ := hTmem t ht
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      cases i with
      | inl c => exact Subgroup.pow_mem _ huΛ _
      | inr v =>
        simp only [xB, Sum.elim_inr]
        split_ifs with h
        · exact Subgroup.one_mem _
        · rcases hyΛ t v with h' | ⟨w, hw, hwy⟩
          · exact absurd h' h
          · have : Units.mk0 (y t v) h = w := Units.ext (by simp [hwy])
            rw [this]; exact hΛle hw
    · rw [Finset.sum_congr rfl fun i _ => hterm t ht i, Finset.sum_coe_sort B₀ (term t), ← hBt]
      exact hBs t
    · intro J hJ hJne
      rw [Finset.sum_congr rfl fun i _ => hterm t ht i]
      have hJB : J.map (Function.Embedding.subtype _) ≠ B t := by
        intro hE
        apply hJne
        refine Finset.eq_univ_iff_forall.2 fun x => ?_
        have hx : x.1 ∈ J.map (Function.Embedding.subtype _) := hE ▸ hBt ▸ x.2
        obtain ⟨j, hj, hjx⟩ := Finset.mem_map.1 hx
        rwa [← Subtype.ext hjx]
      have := hBnd t (J.map (Function.Embedding.subtype _)) (by
          intro i hi; obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi; exact hBt ▸ j.2)
        (Finset.map_nonempty.2 hJ) hJB
      rwa [Finset.sum_map] at this
  have hR := finite_ratios_of_charZero hUE Λ' hΛ'fg aB ⟨Sum.inl d₁, hd₁B⟩ ⟨Sum.inl d₂, hd₂B⟩
  have hmaps : Set.MapsTo (fun t : ℕ => u ^ ((d₁ : ℕ) * t) / u ^ ((d₂ : ℕ) * t)) T
      {r : Fˣ | ∃ x, IsNondegSol Λ' aB x ∧
        r = x ⟨Sum.inl d₁, hd₁B⟩ / x ⟨Sum.inl d₂, hd₂B⟩} :=
    fun t ht => ⟨xB t, hsol t ht, rfl⟩
  have hinj := two_ratio_injective u hu (Fin.val_injective.ne hdne)
  exact hTinf (Set.Finite.of_finite_image (hR.subset (Set.image_subset_iff.2 hmaps))
    hinj.injOn)

end MazowieckiPuchSmertnig2502
