module

public import LogRank.TransversalParity.Charge

/-!
# Excluded patterns modulo four and modulo eight
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Triple

set_option maxHeartbeats 1000000 in
lemma first_arithmetic {d x y : ℕ} (h : 1 ≤ d) (hd : d ≤ 17)
    (hx : 4^d-1 ≤ x+3^d)
    (hy : x*3 ≤ y*3+3^d*d)
    (hb : 4 * (y:ℤ) ≤ (d:ℤ) * ((4:ℤ)^(d-1) - 3^d * 2^2)) : False := by
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨
      d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num at hx hy hb <;> omega

theorem modulo_four : ModularObstruction 2 17 := by
  intro I X _ _ a hd ha b hb h
  have hp : 1 ≤ Fintype.card I := Fintype.card_pos
  have h₁ := core_step (j := 0) ha hp
  simp only [Nat.zero_add,pow_one,Nat.choose_one_right] at h₁
  exact first_arithmetic hp hd (core_start ha) h₁ (h.first_bound ha hb)

#print axioms modulo_four

set_option maxHeartbeats 1000000 in
lemma second_arithmetic {d x y z : ℕ} (h : 2 ≤ d) (hd : d ≤ 15)
    (hx : 4^d-1 ≤ x+3^d)
    (hy : x*3 ≤ y*3+3^d*d)
    (hz : y*9 ≤ z*9+3^d*d.choose 2)
    (hb : 8 * (z:ℤ) ≤ (2*(d:ℤ) + (d-1).choose 2) * ((4:ℤ)^(d-1) - 3^d * 4^2)) : False := by
  rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨
      d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Nat.choose_two_right] at hx hy hz hb <;> omega

theorem modulo_eight : ModularObstruction 4 15 := by
  intro I X _ _ a hd ha b hb h
  have hp : 1 ≤ Fintype.card I := Fintype.card_pos
  have h₁ := core_step (j := 0) ha hp
  simp only [Nat.zero_add,pow_one,Nat.choose_one_right] at h₁
  by_cases hh : 2 ≤ Fintype.card I
  swap
  · have he := h.second_bound ha hb
    have hi : Fintype.card I = 1 := by omega
    rw [hi] at he
    norm_num at he
    omega
  have h₂ := core_step (j := 1) ha hh
  norm_num only [Nat.reduceAdd,Nat.reducePow] at h₂
  exact second_arithmetic hh hd (core_start ha) h₁ h₂ (h.second_bound ha hb)

#print axioms modulo_eight


end LogRank.Transversal
