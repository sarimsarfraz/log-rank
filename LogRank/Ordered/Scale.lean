module
public import LogRank.Ordered.Spread

/-! An explicit constant in the ordered-path recurrence. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable {w : Test E} {D i j u v : ℕ}

def bill (d k : ℕ) := (8192*d^3)^(k-1)

lemma bill_lower (hk : 2 ≤ k) : 8192*d^3 ≤ bill d k := by
  exact Nat.le_self_pow (by omega : k-1 ≠ 0) _

lemma bill_next (hk : 2 ≤ k) : bill d k = 8192*d^3*bill d (k-1) := by
  unfold bill
  rw [← pow_succ',show k-1-1+1 = k-1 by omega]

lemma bill_direct (hd : size m c ≤ d) (hk : d < k) : m*c ≤ bill d k := by
  have hc : c ≤ d := by unfold size at hd; omega
  have hp := (size_pos m c).trans hd
  have hh := time_bound hd
  have hh' : 2*d ≤ 8192*d^3 := by
    have h' := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) d
    omega
  calc
    _ ≤ 2^d*d := Nat.mul_le_mul (by omega) hc
    _ ≤ 2^d*d^d := Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
    _ = (2*d)^d := (mul_pow _ _ _).symm
    _ ≤ (8192*d^3)^d := Nat.pow_le_pow_left hh' _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)

lemma bill_pair (hd : 1 ≤ d) : 102*d*((2*d+3)*(4*d+8)+d) ≤ bill d 2 := by
  have h₁ : 2*d+3 ≤ 5*d := by omega
  have h₂ : 4*d+8 ≤ 12*d := by omega
  have h₃ : d ≤ d^2 := Nat.le_self_pow (by decide) _
  have h₄ := Nat.mul_le_mul h₁ h₂
  have h₅ := Nat.add_le_add h₄ h₃
  have h₆ := Nat.mul_le_mul_left (102*d) h₅
  exact h₆.trans (by unfold bill; norm_num; nlinarith only [Nat.zero_le (d^3)])

lemma buffer_bound (h : 1 ≤ d) (hk : k ≤ d) : buffer k d ≤ 75*d^4 := by
  have h₁ : 1 ≤ d^3 := Nat.one_le_pow _ _ h
  have h₂ : 20*k^2*d+4 ≤ 24*d^3 := by
    have h' := Nat.mul_le_mul_right d (Nat.pow_le_pow_left hk 2)
    linarith only [h',h₁]
  have h₃ := Nat.mul_le_mul h₂ (show d+2 ≤ 3*d by omega)
  have h₄ : 1 ≤ d^4 := Nat.one_le_pow _ _ h
  unfold buffer detectorBits
  linarith only [h₃,h₄]

lemma price_bound (hd : 1 ≤ d) (hk : k ≤ d) (hD : 8192*d^3 ≤ D) :
    price k d D ≤ 2*d*D := by
  have h₁ := buffer_bound hd hk
  have h₂ : d*k ≤ d^4 := calc
    _ ≤ d^2 := by rw [sq]; exact Nat.mul_le_mul_left d hk
    _ ≤ _ := Nat.pow_le_pow_right hd (by decide)
  have h₃ := Nat.mul_le_mul_right D hk
  have h₄ := Nat.mul_le_mul_left d hD
  unfold price
  linarith only [h₁,h₂,h₃,h₄,Nat.zero_le (d^4)]

lemma price_lower (hk : 1 ≤ k) : d ≤ price k d D :=
  (Nat.le_mul_of_pos_right d hk).trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

lemma bill_high (hk : 3 ≤ k) (hkd : k ≤ d) :
    102*d*((2*d+3)*price k d (bill d (k-1))+d) ≤ bill d k := by
  have hd : 1 ≤ d := by omega
  let D := bill d (k-1)
  have hD : 8192*d^3 ≤ D := bill_lower (by omega)
  have h₁ := price_bound hd hkd hD
  have h₂ : 1 ≤ D := by have : 1 ≤ d^3 := Nat.one_le_pow _ _ hd; omega
  have h₃ : d ≤ d^2*D := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) d).trans
    (Nat.le_mul_of_pos_right _ h₂)
  have h₄ := Nat.mul_le_mul (show 2*d+3 ≤ 5*d by omega) h₁
  have h₅ := Nat.mul_le_mul_left (102*d) (Nat.add_le_add h₄ h₃)
  rw [bill_next (by omega : 2 ≤ k)]
  exact h₅.trans (by change _ ≤ 8192*d^3*D; linarith only [Nat.zero_le (d^3*D)])

end LogRank.Ordered
