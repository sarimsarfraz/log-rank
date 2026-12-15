module
public import LogRank.ShortMoves.Budget
public import LogRank.TwoThirds.Values

/-! Deterministic communication for separated finite alphabets with a bounded Euclidean factorization. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] {R : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else 0

lemma bit_inj : Function.Injective bit := by
  intro a b hab
  cases a <;> cases b <;> norm_num [bit] at *

lemma rank_level (M : X → Y → ℝ) (S : Finset ℝ) (v : ℝ)
    (hr : (Matrix.of M).rank ≤ R) (hs : ∀ x y, M x y ∈ S) :
    (Matrix.of fun x y => bit (decide (M x y = v))).rank ≤ (R+1)^S.card := by
  let T := S.erase v
  have he (x : X) (y : Y) :
      bit (decide (M x y = v)) = ∏ z ∈ T, (v-z)⁻¹ * (M x y - z) := by
    by_cases h : M x y = v
    · rw [h]
      have hh : (∏ z ∈ T, (v-z)⁻¹ * (v-z)) = 1 := by
        exact prod_eq_one fun z hz => inv_mul_cancel₀ (sub_ne_zero.mpr (mem_erase.mp hz).1.symm)
      simp [bit,hh]
    have hm : M x y ∈ T := mem_erase.mpr ⟨h,hs x y⟩
    rw [prod_eq_zero hm (by simp)]
    simp [bit,h]
  simp_rw [he]
  exact (((TwoThirds.Factors.full M).interpolate v T).rank_le).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hr _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) card_erase_le))

theorem alphabet : Alphabet := by
  intro X Y ι _ _ _ M S R G u v hr hg hm hS hs hu hv h
  have hb := boxes M u v hS hs (by linarith : 0 ≤ G) hu hv h hm
  have ht (z : ℝ) := box_protocol (hb.map fun r => decide (r = z)) bit_inj
    (rank_level M S z hm hS)
  refine ⟨_,value_protocol_of_levels M S hS ht,?_⟩
  rw [Nat.cast_mul]
  exact input_budget hr hg _

end LogRank.ShortMoves
