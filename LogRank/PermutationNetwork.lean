module
public import LogRank.PermutationNetwork.Pack

/-!
# A fixed logarithmic network with even local permutations

A binary network of depth 2k is adjusted to have even total parity
in every layer. Each adjusted layer is replaced by two layers of
locally even permutations, and each of those uses at most two layers
to meet the five-point minimum. The upper bound is eight points.
-/

@[expose] public section
noncomputable section
namespace LogRank.PermutationNetwork
open Equiv Finset
open scoped Classical


/-- The whole sequence of switch locations is fixed before σ is specified. -/
theorem network_sharp (X : Type) [Fintype X] [DecidableEq X] (hX : 5 ≤ Fintype.card X) :
    ∃ L : List (List (Finset X)), L.length = 8 * Nat.clog 2 (Fintype.card X) ∧
      (∀ B ∈ L, B.Pairwise Disjoint ∧ ∀ b ∈ B, 5 ≤ b.card ∧ b.card ≤ 8) ∧
      ∀ σ : Perm X, σ.sign = 1 →
        ∃ π : List (Perm X), List.Forall₂ layer L π ∧ π.prod = σ := by
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq (show 2 ≤ (univ : Finset X).card by
    rw [card_univ]; omega)
  obtain ⟨L,hL,hL',hl⟩ := binary_network X
  obtain ⟨R,hR,hR',hr⟩ := Parity.stages hT L hL'
  obtain ⟨D,hD,hD',hd⟩ := Pack.stages hX hR'
  refine ⟨D,by omega,fun b hb => ⟨(hD' b hb).disjoint,(hD' b hb).size⟩,fun σ hσ => ?_⟩
  apply hd
  simpa only [one_mul] using hr 1 σ (by simp) (hl σ) (by rwa [one_mul])

theorem network : Network := by
  intro X _ _ hX
  obtain ⟨L,hL,h,hl⟩ := network_sharp X hX
  refine ⟨L,by omega,fun b hb => ⟨(h b hb).1,fun c hc => ?_⟩,hl⟩
  have hu := (h b hb).2 c hc
  exact ⟨hu.1,hu.2.trans (by decide)⟩

end LogRank.PermutationNetwork
