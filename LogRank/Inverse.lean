module
public import LogRank.Closure.Copies
public import LogRank.Embedded

/-! The normalized convolution-square inverse theorem. -/
@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace LogRank
open Closure

theorem inverse_theorem : InverseTheorem := by
  by_contra hn
  obtain ⟨X⟩ := model_of_failure hn
  obtain ⟨k,hk,ha,hm⟩ := maximize X
  obtain ⟨N,hN,hRamsey⟩ := ramsey_embedded k hk
  obtain ⟨I,_,_,E,g,J,hE,hv,hg,hess,hJ⟩ := ha
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have : Nonempty I := (card_pos.mp (show J.card > 0 by omega)).to_subtype.map Subtype.val
  obtain ⟨F,Z,hF,hcopy⟩ := copy_family hE hv hg hess N
  obtain ⟨S,z,hS,hcard,hchange⟩ := realize hm hF Z
  let u := (equivFinOfCardEq hJ).symm
  let φ : (Fin N × Fin k) ↪ (Fin N × I) :=
    ⟨fun p => (p.1,(u p.2).val), by
      intro a b he
      exact Prod.ext (congrArg (@Prod.fst (Fin N) I) he)
        (u.injective (Subtype.ext (congrArg (@Prod.snd (Fin N) I) he)))⟩
  refine hRamsey _ φ S z hcard ?_ hchange
  intro i
  have he : (univ.image fun j : Fin k => φ (i,j)) = J.image (fun j => (i,j)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨_,(u j).property,rfl⟩
    · intro hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      obtain ⟨b,hb⟩ := u.surjective ⟨j,hj⟩
      exact mem_image.mpr ⟨b,mem_univ _,Prod.ext rfl (congrArg Subtype.val hb)⟩
  rw [he]
  apply hS
  rw [← hJ]
  exact hcopy i

end LogRank
