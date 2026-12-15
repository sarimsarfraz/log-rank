module

public import LogRank.AltProjective.Conjugate
public import LogRank.AltProjective.Detection
public import LogRank.AltProjective.Patch

/-!
# Splitting central extensions in small degree
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

open GroupEntropy Interaction.Clifford Sections
open Real (log log_le_log)
open scoped Matrix

variable {E A ι : Type} [Group E] [Group A] [Fintype ι] [DecidableEq ι]
  {π : E →* A} {U : URep E ι}

/-- A large alternating group with a small-dimensional representation
detecting the kernel splits its central extension. -/
theorem Cover.split_alt {α : Type} [Fintype α] [DecidableEq α] [Fintype E] [Nonempty ι]
    {p : E →* alternatingGroup α} (c : Cover p) (h : Detects p U)
    (hs : 10 + 40 * log (Fintype.card ι:ℝ) ≤ Fintype.card α) :
    ∃ F : alternatingGroup α →* E, (∀ x, p (F x) = x) ∧ ∀ x, F x ∈ derived p ⊤ := by
  have hl := Real.log_natCast_nonneg (Fintype.card ι)
  have hα : 10 ≤ Fintype.card α := by
    exact_mod_cast (show (10:ℝ) ≤ Fintype.card α by linarith only [hl,hs])
  let n := ⌊4 * log (Fintype.card ι:ℝ)⌋₊ + 1
  have hn : 10*n ≤ Fintype.card α := by
    have hi := Nat.floor_le (show 0 ≤ 4 * log (Fintype.card ι:ℝ) by positivity)
    have hh : 10*(n:ℝ) ≤ Fintype.card α := by
      unfold n
      rw [Nat.cast_succ]
      linarith only [hs,hi]
    exact_mod_cast hh
  obtain ⟨B,hB,hd⟩ := AltTuple.blocks α hn
  obtain ⟨i,hi⟩ := c.some_clean h (fun i => AA (B i))
    (fun i => AA_perfect (by rw [hB]; decide))
    (fun _ _ hij => AA_disjoint (hd hij)) (by
      rw [Fintype.card_fin,show n = _ + 1 from rfl,Nat.cast_succ]
      exact Nat.lt_floor_add_one _)
  have hp : ⁅(⊤ : Subgroup (alternatingGroup α)),(⊤ : Subgroup (alternatingGroup α))⁆ = ⊤ := by
    have hf := AA_perfect (show 5 ≤ (univ : Finset α).card by rw [card_univ]; omega)
    rwa [AA_univ] at hf
  apply c.split hp
  rw [← AA_univ]
  apply c.patch_all
  intro u hu huc
  obtain ⟨v,huv,_,hv⟩ := exists_subsuperset_card_eq hu huc (by rw [card_univ]; exact hα)
  exact (hi.transport c (by rw [hB]; decide) ((hB i).trans hv.symm)).mono (AA_mono huv)

end LogRank.AltProjective
