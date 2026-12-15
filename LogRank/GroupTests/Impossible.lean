module

public import LogRank.GroupTests.Process
public import LogRank.Embedded

/-! No sequence with vanishing average cost can satisfy the structural
hypotheses. Disjoint copies of a maximal support force a forbidden
finite family after the simultaneous test construction. -/

@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset

namespace LogRank.GroupTests

open GroupClosure

theorem impossible (X : Model) (D : ∀ i, Data (X.P i) (X.p i))
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, (D i).cost ≤ ε) : False := by
  obtain ⟨k, hk, ha, hm⟩ := maximize X
  obtain ⟨N, hN, hRamsey⟩ := ramsey_embedded k hk
  obtain ⟨I, _, _, E, g, J, hE, hv, hg, hess, hJ⟩ := ha
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nonempty I := (card_pos.mp (show J.card > 0 by omega)).to_subtype.map Subtype.val
  obtain ⟨F, S, w, hF, hs, hcopy⟩ := copy_family hE hv hg hess N
  rw [hJ] at hs
  obtain ⟨M, V, v, hM, _, hb, hi, hw⟩ := maximize_partition hF hk hs
  obtain ⟨T, z, ht, hz, hchange⟩ := realize hm hc hM hb hi
  have hst : S ⊆ T := fun e he => ht (mem_available.mpr ⟨hs.card e he, w e, hw e he⟩)
  let u := (equivFinOfCardEq hJ).symm
  let φ : (Fin N × Fin k) ↪ (Fin N × I) :=
    ⟨fun p => (p.1, (u p.2).val), by
      intro a b he
      exact Prod.ext (congrArg (@Prod.fst (Fin N) I) he)
        (u.injective (Subtype.ext (congrArg (@Prod.snd (Fin N) I) he)))⟩
  refine hRamsey _ φ T z hz ?_ hchange
  intro i
  have he : (univ.image fun j : Fin k => φ (i, j)) = J.image (fun j => (i, j)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨j, _, rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨_, (u j).property, rfl⟩
    · intro hp
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      obtain ⟨b, hb⟩ := u.surjective ⟨j, hj⟩
      exact mem_image.mpr ⟨b, mem_univ _, Prod.ext rfl (congrArg Subtype.val hb)⟩
  rw [he]
  exact hst (hcopy i)

end LogRank.GroupTests
