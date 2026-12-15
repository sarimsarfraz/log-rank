module

public import LogRank.PowersRank.Basic
public import LogRank.PowersRank.Copies
public import LogRank.PowersRegular

/-!
# Finite matrix to regularized ensemble and all copy ranks
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRank
open Entropy PowersEntropy Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} [Fintype X] [Fintype Y]

open PowersRegular

lemma reduced_columns (M : Matrix X Y ℝ) :
    ∃ T : Finset Y, Fintype.card ↥T = M.rank ∧
      ∀ S : Finset X, rankOn M S univ ≤ rankOn M S T := by
  obtain ⟨T,_,hc,hs⟩ := basis_exists Mᵀ univ univ
  rw [rankOn_transpose,rankOn_univ] at hc
  refine ⟨T,(Fintype.card_coe T).trans hc,?_⟩
  intro S
  have h := (hs.extend (subset_univ S) Subset.rfl).rank_le
  rwa [rankOn_transpose,rankOn_transpose] at h

/-- First remove redundant columns. The surviving coordinate chart
still detects the rank of every restriction to a subset of rows. -/
theorem of_regularization (hr : Regularization) : RowAdapter := by
  intro X Y _ _ M p K hR hK hM hs
  obtain ⟨T,hc,ht⟩ := reduced_columns M
  let N := M.submatrix id (fun i : T => i.val)
  have hsp : Spread p N.row K := by
    intro S hS
    rw [hc] at hS ⊢
    obtain ⟨U,hu,he,hi⟩ := independent_rows M S T
    refine ⟨U,hu,?_,hi⟩
    rw [he]
    exact (hs S hS).trans_le (Nat.mul_le_mul_left _ (ht S))
  obtain ⟨r,hl,hu,e,hi,he,L,hL⟩ := hr p N.row (hc.symm ▸ hR) hK (fun x i => hM x i) hsp
  rw [hc] at hl hu
  exact ⟨r,hl,hu,e,hi,he,fun m => (copied_rank N e L hL m).trans
    (rowPower_submatrix_le M m id (fun i : T => i.val))⟩

theorem adaptRows : RowAdapter :=
  of_regularization regularize

end LogRank.PowersRank
