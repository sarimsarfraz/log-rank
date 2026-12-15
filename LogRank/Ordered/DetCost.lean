module
public import LogRank.Ordered.Projected

/-! Counting the determinant expansions independently of the ambient dimension. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}


theorem positions (hd : size m c ≤ d) (hr : r ≤ m) :
    Fintype.card (Times l r k) ≤ 2^(d*k) := by
  change Fintype.card (Fin k → ↥(Icc l r)) ≤ _
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.card_Icc,pow_mul]
  exact Nat.pow_le_pow_left ((show r+1-l ≤ m+2 by omega).trans (time_bound hd)) _

lemma det_bound (hk : 1 ≤ k) (hkd : k ≤ d) (ht : t ≤ k) :
    detCost k t d ≤ 2^(3*k^2*d) := by
  have hf : k.factorial ≤ 2^(d*k) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow k).trans
      (Nat.pow_le_pow_left (hkd.trans Nat.lt_two_pow_self.le) _)
  have ha : d*k ≤ k^2*d := by
    rw [mul_comm d]
    exact Nat.mul_le_mul_right d (Nat.le_self_pow (by decide) _)
  have hb : ((d+1)*t)*k ≤ 2*(k^2*d) := calc
    _ ≤ ((2*d)*k)*k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) ht)
    _ = _ := by ring
  unfold detCost
  rw [← pow_mul,← pow_mul]
  refine (Nat.mul_le_mul_right _ hf).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by linarith only [ha,hb])

lemma expansion_bound (hd : size m c ≤ d) (hr : r ≤ m)
    (hk : 1 ≤ k) (hkd : k ≤ d) (ht : t ≤ k) :
    Fintype.card (Times l r k) * (detCost k t d * detCost k t d) ≤
      2^(detectorBits k d - 1) := by
  have hf := det_bound hk hkd ht
  refine (Nat.mul_le_mul (positions hd hr) (Nat.mul_le_mul hf hf)).trans ?_
  rw [← pow_add,← pow_add,detectorBits]
  apply Nat.pow_le_pow_right (by decide)
  have ha : d*k ≤ k^2*d := by
    rw [mul_comm d]
    exact Nat.mul_le_mul_right d (Nat.le_self_pow (by decide) _)
  have hb : 1 ≤ k^2*d := Nat.succ_le_of_lt (by have hd' := hk.trans hkd; positivity)
  rw [show 3*k^2*d = 3*(k^2*d) by ring,show 20*k^2*d = 20*(k^2*d) by ring]
  omega

lemma detector_pos (hk : 1 ≤ k) (hd : 1 ≤ d) : 0 < detectorBits k d := by
  unfold detectorBits
  positivity

end LogRank.Ordered
