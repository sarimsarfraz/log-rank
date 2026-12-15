module
public import LogRank.SpanWalk.Convert

/-! Solving the recurrence at logarithmic degree k+1. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}


variable {K : ℕ}

def charge (K d k : ℕ) := 2^40 * K^6 * d^3 * (1024*K*d)^(k-2)

lemma initial (hc : c ≤ d) (hd : 1 ≤ d) (hK : 1 ≤ K) :
    102*d*(pairCost d c + pairCost d c + d) ≤ charge K d 2 := by
  have h₁ := Nat.mul_le_mul (show d+1 ≤ 2*d by omega)
    (show uniformCost d c ≤ 7*d by unfold uniformCost; omega)
  have h₂ : d ≤ d^2 := Nat.le_self_pow (by decide) _
  have h₃ : pairCost d c ≤ 15*d^2 := by
    unfold pairCost
    linarith only [h₁,h₂,hc]
  have h₄ : pairCost d c + pairCost d c + d ≤ 31*d^2 := by omega
  have h₅ := Nat.mul_le_mul_left (102*d) h₄
  have h₆ : 1 ≤ K^6 := Nat.one_le_pow _ _ hK
  refine h₅.trans ?_
  unfold charge
  rw [show 2-2 = (0:ℕ) by decide, pow_zero,mul_one]
  rw [show 102*d*(31*d^2) = 3162*d^3 by ring]
  exact Nat.mul_le_mul_right _ (by norm_num; omega)

lemma cost_cube (ha : 1 ≤ a) : priorityCost a ≤ 182*a^3 := by
  have h₁ := Nat.mul_le_mul_right a (show 3*a+5 ≤ 8*a by omega)
  have h₂ := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) a
  have h₃ : 3*a+2+(3*a+5)*a ≤ 13*a^2 := by
    linarith only [h₁,h₂,ha]
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul_left 7 h₃) (show a+1 ≤ 2*a by omega)
  exact h₄.trans_eq (by ring)

lemma charge_lower (hK : 1 ≤ K) (hd : 1 ≤ d) :
    2^40*K^6*d^3 ≤ charge K d k := by
  exact Nat.le_mul_of_pos_right _ (by positivity)

lemma anchor_le (hk : 2 ≤ k) (hK : k ≤ K) (hd : 1 ≤ d) (hc : c ≤ d)
    (hD : 2^40*K^6*d^3 ≤ D) :
    anchorCost k d D c ≤ 2*K*D := by
  have hpos : 1 ≤ K := by omega
  have h₁ : priorityCost (3*k^2*d) ≤ 4914*K^6*d^3 := calc
    _ ≤ 182*(3*k^2*d)^3 := cost_cube (by change 0 < _; positivity)
    _ = 4914*k^6*d^3 := by ring
    _ ≤ _ := by gcongr
  have h₂ : k*c ≤ K^6*d^3 :=
    Nat.mul_le_mul (hK.trans (Nat.le_self_pow (by decide) _))
      (hc.trans (Nat.le_self_pow (by decide) _))
  have h₃ : 1 ≤ K^6*d^3 := by change 0 < _; positivity
  have h₄ : 2*D ≤ k*D := Nat.mul_le_mul_right _ hk
  have h₅ := Nat.mul_le_mul_right D hK
  unfold anchorCost
  linarith only [h₁,h₂,h₃,h₄,h₅,hD]

lemma raise (hk : 3 ≤ k) (hK : k ≤ K) (hd : 1 ≤ d) (hc : c ≤ d) :
    102*d*(anchorCost k d (charge K d (k-1)) c + anchorCost k d (charge K d (k-1)) c + d) ≤
      charge K d k := by
  let D := charge K d (k-1)
  have hp : 1 ≤ K := by omega
  have hD : 2^40*K^6*d^3 ≤ D := charge_lower hp hd
  have ha := anchor_le (by omega) hK hd hc hD
  have h₁ : d ≤ D := calc
    _ ≤ d^3 := Nat.le_self_pow (by decide) _
    _ ≤ 2^40*K^6*d^3 := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ _ := hD
  have h₂ : d ≤ K*D := h₁.trans (Nat.le_mul_of_pos_left _ hp)
  have h₃ : anchorCost k d D c + anchorCost k d D c + d ≤ 5*K*D := by
    linarith only [ha,h₂]
  have heq : charge K d k = 1024*K*d*D := by
    unfold D charge
    conv_lhs => rw [show k-2 = (k-1-2)+1 by omega,pow_succ]
    ring
  rw [heq]
  exact (Nat.mul_le_mul_left (102*d) h₃).trans (by linarith only [Nat.zero_le (K*d*D)])

end LogRank.SpanWalk
