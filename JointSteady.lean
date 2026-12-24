module

public import JointEig

/-!
# JointSteady: maps acting by scalars on joint eigenspaces

If `C` acts on every joint eigenspace `E_p` of the commuting diagonalisable pair `(A, B)` as a
scalar `f p`, the scalars on the nonzero `E_p` are nonzero and pairwise have quotients that are
not roots of unity, then `C` is steady and its distinct eigenvalues are in bijection with the
nonzero joint eigenspaces (proof of Lemma 4.10 (P1): `C = A*^k B^{k'}`).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]

/-- A map acting as the scalar `f p` on each joint eigenspace `E_p`, with nonzero scalars whose
pairwise quotients on distinct nonzero `E_p` are not roots of unity, is steady and has exactly as
many distinct eigenvalues as there are nonzero joint eigenspaces. -/
theorem isSteady_of_jointEigenspace [FiniteDimensional Ω U] {A B C : Module.End Ω U}
    (hAB : Commute A B) (hA : IsDiag A) (hB : IsDiag B) (f : Ω × Ω → Ω)
    (hC : ∀ p : Ω × Ω, ∀ v ∈ jointEigenspace A B p, C v = f p • v)
    (hf0 : ∀ p, jointEigenspace A B p ≠ ⊥ → f p ≠ 0)
    (hsep : ∀ p p', jointEigenspace A B p ≠ ⊥ → jointEigenspace A B p' ≠ ⊥ → p ≠ p' →
      ∀ m : ℕ, 0 < m → (f p / f p') ^ m ≠ 1) :
    IsSteady C ∧ numEig C = {p : Ω × Ω | jointEigenspace A B p ≠ ⊥}.ncard := by
  set S := {p : Ω × Ω | jointEigenspace A B p ≠ ⊥} with hS
  have htop := iSup_jointEigenspace_eq_top hAB hA hB
  -- each joint eigenspace lies in an eigenspace of `C`
  have hle : ∀ p, jointEigenspace A B p ≤ Module.End.eigenspace C (f p) := fun p v hv =>
    Module.End.mem_eigenspace_iff.2 (hC p v hv)
  have hdiag : IsDiag C := by
    unfold IsDiag
    rw [eq_top_iff, ← htop]
    exact iSup_le fun p => (hle p).trans (le_iSup (Module.End.eigenspace C) (f p))
  -- the eigenvalues of `C` are exactly the scalars on nonzero joint eigenspaces
  have heig : ∀ μ, C.HasEigenvalue μ ↔ μ ∈ f '' S := by
    intro μ
    rw [Module.End.hasEigenvalue_iff]
    constructor
    · intro hμ
      by_contra hn
      apply hμ
      have hsub : (⊤ : Submodule Ω U) ≤ ⨆ ν, ⨆ (_ : ν ≠ μ), Module.End.eigenspace C ν := by
        rw [← htop]
        refine iSup_le fun p => ?_
        by_cases hp : jointEigenspace A B p = ⊥
        · rw [hp]; exact bot_le
        · have hne : f p ≠ μ := fun h => hn ⟨p, hp, h⟩
          exact (hle p).trans (le_trans (le_iSup_of_le hne le_rfl)
            (le_iSup (fun ν => ⨆ (_ : ν ≠ μ), Module.End.eigenspace C ν) (f p)))
      have hdisj := Module.End.eigenspaces_iSupIndep C μ
      exact eq_bot_iff.2 fun v hv =>
        (Submodule.disjoint_def.1 hdisj) v hv (hsub Submodule.mem_top)
    · rintro ⟨p, hp, rfl⟩ hbot
      exact hp (eq_bot_iff.2 (hbot ▸ hle p))
  -- `f` is injective on `S`
  have hinj : Set.InjOn f S := by
    intro p hp p' hp' h
    by_contra hne
    have := hsep p p' hp hp' hne 1 one_pos
    rw [h, pow_one, div_self (hf0 p' hp')] at this
    exact this rfl
  refine ⟨⟨hdiag, ?_⟩, ?_⟩
  · intro μ ν hμ hν hμν m hm
    obtain ⟨p, hp, rfl⟩ := (heig μ).1 hμ
    obtain ⟨p', hp', rfl⟩ := (heig ν).1 hν
    exact hsep p p' hp hp' (fun h => hμν (h ▸ rfl)) m hm
  · unfold numEig
    rw [show {μ | C.HasEigenvalue μ} = f '' S from Set.ext heig]
    simp only [Set.ncard_def, hinj.encard_image]

end MazowieckiPuchSmertnig2502
