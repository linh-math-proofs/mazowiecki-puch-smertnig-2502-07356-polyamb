module

public import Defs4
public import Mathlib.Order.SupIndep
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# RefineSeq: the subspaces `W(m)` of Lemma 4.8 and their independence

For a family `E_1, …, E_q` of subspaces (the eigenspaces `W_a` of a steady `A`), a map `B` and a
sequence `m ∈ [q]^ℕ`, let `W(m) = {v : B^t v ∈ E_{m_t} for all t ≥ 0}`.  Then `W(m) ⊆ E_{m_0}`,
`B W(m) ⊆ W(σ m)` for the shift `σ`, and, if the `E_a` are independent and `B` is injective,
the `W(m)` are independent (Lemma 4.8, step (i): separate two distinct sequences at some time
`t` by applying `B^t` and the independence of the `E_a`).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]

/-- `W(m) = {v : B^t v ∈ E (m t) for all t}`. -/
def seqSpace {q : ℕ} (E : Fin q → Submodule Ω U) (B : Module.End Ω U) (m : ℕ → Fin q) :
    Submodule Ω U :=
  ⨅ t : ℕ, (E (m t)).comap (B ^ t)

theorem seqSpace_le {q : ℕ} (E : Fin q → Submodule Ω U) (B : Module.End Ω U) (m : ℕ → Fin q) :
    seqSpace E B m ≤ E (m 0) := by
  intro v hv
  have := (Submodule.mem_iInf _).1 hv 0
  simpa using this

/-- `B W(m) ⊆ W(σ m)`, `σ` the shift. -/
theorem map_seqSpace_le {q : ℕ} (E : Fin q → Submodule Ω U) (B : Module.End Ω U)
    (m : ℕ → Fin q) : (seqSpace E B m).map B ≤ seqSpace E B (fun t => m (t + 1)) := by
  rintro _ ⟨v, hv, rfl⟩
  refine (Submodule.mem_iInf _).2 fun t => ?_
  have := (Submodule.mem_iInf _).1 hv (t + 1)
  rw [Submodule.mem_comap] at this ⊢
  rw [pow_succ] at this
  exact this

/-- Pointwise meets of two independent families are independent. -/
private lemma iSupIndep_inf_prod {α β : Type*} {F : α → Submodule Ω U} {V : β → Submodule Ω U}
    (hF : iSupIndep F) (hV : iSupIndep V) :
    iSupIndep (fun p : α × β => F p.1 ⊓ V p.2) := by
  rw [iSupIndep_def]
  rintro ⟨a, b⟩
  set X := ⨆ (a' : α) (_ : a' ≠ a), F a'
  set Y := F a ⊓ ⨆ (b' : β) (_ : b' ≠ b), V b'
  have hle : (⨆ (j : α × β) (_ : j ≠ (a, b)), F j.1 ⊓ V j.2) ≤ X ⊔ Y := by
    refine iSup₂_le fun ⟨a', b'⟩ hne => ?_
    by_cases ha : a' = a
    · subst ha
      have hb : b' ≠ b := fun h => hne (by rw [h])
      exact le_sup_of_le_right (inf_le_inf_left _ (le_iSup₂_of_le b' hb le_rfl))
    · exact le_sup_of_le_left (inf_le_left.trans (le_iSup₂_of_le a' ha le_rfl))
  refine Disjoint.mono_right hle ?_
  rw [disjoint_iff]
  have hY : Y ≤ F a := inf_le_left
  have h1 : F a ⊓ (X ⊔ Y) = Y := by
    rw [← inf_sup_assoc_of_le X hY, (hF a).eq_bot, bot_sup_eq]
  refine le_bot_iff.1 ?_
  change F a ⊓ V b ⊓ (X ⊔ Y) ≤ ⊥
  calc F a ⊓ V b ⊓ (X ⊔ Y) = V b ⊓ (F a ⊓ (X ⊔ Y)) := by rw [inf_comm (F a), inf_assoc]
    _ = V b ⊓ Y := by rw [h1]
    _ ≤ V b ⊓ ⨆ (b' : β) (_ : b' ≠ b), V b' := inf_le_inf_left _ inf_le_right
    _ = ⊥ := (hV b).eq_bot
    _ ≤ ⊥ := le_rfl

/-- Preimages of an independent family under an injective map are independent. -/
private lemma iSupIndep_comap {β : Type*} {V : β → Submodule Ω U} (hV : iSupIndep V)
    {B : Module.End Ω U} (hB : Function.Injective B) :
    iSupIndep (fun j => (V j).comap B) := by
  rw [iSupIndep_def]
  intro j
  rw [Submodule.disjoint_def]
  intro x hx hsup
  have hle : (⨆ (j' : β) (_ : j' ≠ j), (V j').comap B) ≤ (⨆ (j' : β) (_ : j' ≠ j), V j').comap B :=
    iSup₂_le fun j' hj' => Submodule.comap_mono (le_iSup₂_of_le j' hj' le_rfl)
  have h0 : B x = 0 := Submodule.disjoint_def.1 (hV j) _ hx (hle hsup)
  exact hB (h0.trans (map_zero B).symm)

/-- Finite-horizon spaces `V_L(i) = {v : B^t v ∈ E (i t) for all t < L}`. -/
private def horizon {q : ℕ} (E : Fin q → Submodule Ω U) (B : Module.End Ω U) :
    (L : ℕ) → (Fin L → Fin q) → Submodule Ω U
  | 0, _ => ⊤
  | L + 1, i => E (i 0) ⊓ (horizon E B L (Fin.tail i)).comap B

private lemma iSupIndep_horizon {q : ℕ} (E : Fin q → Submodule Ω U) (hE : iSupIndep E)
    {B : Module.End Ω U} (hB : Function.Injective B) (L : ℕ) :
    iSupIndep (horizon E B L) := by
  induction L with
  | zero => exact iSupIndep_subsingleton _
  | succ L ih =>
    have hP := iSupIndep_inf_prod hE (iSupIndep_comap ih hB)
    have hinj : Function.Injective (fun i : Fin (L + 1) → Fin q => (i 0, Fin.tail i)) := by
      intro i j h
      simp only [Prod.mk.injEq] at h
      rw [← Fin.cons_self_tail i, ← Fin.cons_self_tail j, h.1, h.2]
    exact hP.comp hinj

private lemma seqSpace_le_horizon {q : ℕ} (E : Fin q → Submodule Ω U) (B : Module.End Ω U)
    (L : ℕ) : ∀ m : ℕ → Fin q, seqSpace E B m ≤ horizon E B L (fun t => m t) := by
  induction L with
  | zero => intro m; exact le_top
  | succ L ih =>
    intro m
    refine le_inf (seqSpace_le E B m) ?_
    rw [← Submodule.map_le_iff_le_comap]
    exact (map_seqSpace_le E B m).trans (ih (fun t => m (t + 1)))

/-- Finitely many distinct sequences are separated by their restrictions to some `[0, L)`. -/
private lemma exists_horizon_injOn {q : ℕ} (s : Finset (ℕ → Fin q)) :
    ∃ L : ℕ, Set.InjOn (fun (m : ℕ → Fin q) (t : Fin L) => m t) s := by
  classical
  let d : (ℕ → Fin q) × (ℕ → Fin q) → ℕ := fun p =>
    if h : ∃ t, p.1 t ≠ p.2 t then Nat.find h + 1 else 0
  refine ⟨(s ×ˢ s).sup d, fun m hm m' hm' heq => ?_⟩
  by_contra hne
  have h : ∃ t, m t ≠ m' t := by
    by_contra h'; push Not at h'; exact hne (funext h')
  have hlt : Nat.find h < (s ×ˢ s).sup d := by
    have : d (m, m') ≤ (s ×ˢ s).sup d := Finset.le_sup (Finset.mem_product.2 ⟨hm, hm'⟩)
    rw [show d (m, m') = Nat.find h + 1 from by simp [d, h]] at this
    omega
  exact Nat.find_spec h (congrFun heq ⟨Nat.find h, hlt⟩)

/-- **Lemma 4.8, step (i).** The `W(m)` are independent: finitely many distinct sequences are
separated at a finite horizon `L`, where the spaces `V_L` are independent by induction on `L`. -/
theorem iSupIndep_seqSpace {q : ℕ} (E : Fin q → Submodule Ω U) (hE : iSupIndep E)
    {B : Module.End Ω U} (hB : Function.Injective B) : iSupIndep (seqSpace E B) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum
  obtain ⟨L, hL⟩ := exists_horizon_injOn s
  have hsub : iSupIndep (fun m : s => seqSpace E B m.1) := by
    refine iSupIndep.mono ((iSupIndep_horizon E hE hB L).comp hL.injective) ?_
    intro m
    exact seqSpace_le_horizon E B L m.1
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hsub
  intro m hm
  have := hsub Finset.univ (fun m : s => v m.1) (fun m _ => hv m.1 m.2)
    (by rw [Finset.sum_coe_sort s v]; exact hsum) ⟨m, hm⟩ (Finset.mem_univ _)
  exact this

end MazowieckiPuchSmertnig2502
