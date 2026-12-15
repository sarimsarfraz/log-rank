module
public import LogRank.PPTCounts.Partition
public import LogRank.PPTFlags.Mask

/-! Split the tested sites according to a fixed bit pattern. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Counts
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample

variable {X A : Type} {B S R U V : X → Type}

abbrev kept (b : Bits R) (j : X) := {r : R j // b j r = false}

def stay (b : Bits R) : Picks (kept b) R := fun _ => ⟨Subtype.val,Subtype.val_injective⟩

lemma picked {b : Bits R} (j : X) (r : Site.Rest (stay b j)) : b j r.val = true := by
  cases h : b j r.val
  · exact (r.property ⟨⟨_,h⟩,rfl⟩).elim
  · rfl

lemma stay_matches (A : Type) (B : X → Type) (b : Bits R) :
    Matches b (Sites.split A B (stay b)) := by
  intro x y
  obtain ⟨u,rfl⟩ := (Sites.split A B (stay b)).symm.surjective x
  obtain ⟨v,rfl⟩ := (Sites.split A B (stay b)).symm.surjective y
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  apply (Sites.split A B (stay b)).symm.injective
  rw [Equiv.symm_apply_apply]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext j r
    change u.2 j r.val = if b j r.val then v.2 j r.val else u.2 j r.val
    simp [r.property]
  · funext j r
    change v.2 j r.val = if b j r.val then v.2 j r.val else u.2 j r.val
    simp [picked j r]

end LogRank.PPT.Counts
