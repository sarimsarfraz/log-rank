module
public import LogRank.TangentArity.Adapted

/-!
# Factorial growth of an exponential envelope

Keeping the sharp leading coefficient is important here. A constant
raised to the tensor degree before taking the high moment would not
suffice in the entropy recurrence.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {ε t R : ℝ} {l m n : ℕ}

def center (l : ℕ) (ε t : ℝ) := (l:ℝ) / exp 1 * exp ((1-ε)*t/l)

lemma center_pos (hl : 0 < l) : 0 < center l ε t := by unfold center; positivity

lemma center_base (hl : 0 < l) (he : 0 < ε) (hu : ε ≤ 1/2) (ht : 0 ≤ t) :
    (l:ℝ) ≤ 4 * center l ε t := by
  have hv : 1 ≤ exp ((1-ε)*t/l) :=
    one_le_exp (div_nonneg (mul_nonneg (by linarith) ht) (by positivity))
  have hh := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ (l:ℝ)/exp 1 by positivity)
  rw [mul_one] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
  rw [← mul_div_assoc,le_div_iff₀ (exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right exp_one_four (by positivity)

lemma center_t (hl : 0 < l) (he : 0 < ε) (hu : ε ≤ 1/2) (ht : 0 ≤ t) :
    √t ≤ (1+2*ε) * √(center l ε t) := by
  have hc : 0 < center l ε t := center_pos hl
  have hv : (1-ε)*t ≤ center l ε t := by
    have hh := add_one_le_exp ((1-ε)*t/l - 1)
    rw [sub_add_cancel,exp_sub] at hh
    rw [div_le_div_iff₀ (by positivity) (exp_pos _)] at hh
    unfold center
    rw [div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),mul_comm (l:ℝ)]
    exact hh
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt hc.le]
  have hm : 1 ≤ (1+2*ε)*(1-ε) := by nlinarith only [he,hu]
  have ha := mul_le_mul_of_nonneg_right hm ht
  have hb := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+2*ε by positivity)
  have hd : 1+2*ε ≤ (1+2*ε)^2 := by nlinarith only [he,sq_nonneg ε]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hd hc.le]

lemma center_shift (hl : 0 < l) (he : 0 < ε) (hu : ε ≤ 1/2) (ht : 0 ≤ t)
    (hr : 4*(R+4)^2 ≤ ε^2*l) :
    R + (4 + (1+ε) * √t) ≤ (1+8*ε)*√(center l ε t) := by
  have hc : 0 < center l ε t := center_pos hl
  have hh : R+4 ≤ ε*√(center l ε t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hc.le]
    linarith only [hr,mul_le_mul_of_nonneg_left (center_base hl he hu ht) (sq_nonneg ε)]
  have hm : ε + (1+ε)*(1+2*ε) ≤ 1+8*ε := by nlinarith only [he,hu]
  rw [← add_assoc]
  refine (add_le_add hh (mul_le_mul_of_nonneg_left (center_t hl he hu ht)
    (by positivity : 0 ≤ 1+ε))).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hm (sqrt_nonneg _)

lemma center_pow (hl : 0 < l) :
    center l ε t ^ l ≤ (l.factorial:ℝ) * exp ((1-ε)*t) := by
  unfold center
  rw [mul_pow,← exp_nat_mul,mul_div_cancel₀ _ (by positivity : (l:ℝ) ≠ 0)]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [div_pow,← exp_nat_mul,mul_one,div_le_iff₀ (exp_pos _),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (by positivity) _)

lemma shift_power (hm : 0 < m) (he : 2*(m:ℝ)*ε = 1) :
    (1+8*ε)^m ≤ 256 := by
  have hp : 0 < ε := pos_of_mul_pos_right (by rw [he]; norm_num) (by positivity)
  rw [add_comm]
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
  rw [← exp_nat_mul,show (m:ℝ)*(8*ε) = (↑(4:ℕ):ℝ)*1 by push_cast; linarith only [he],
    exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le exp_one_four 4).trans (by norm_num)

end LogRank.TangentArity.Transport

