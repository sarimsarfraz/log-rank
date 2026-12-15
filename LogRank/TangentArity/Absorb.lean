module
public import LogRank.TangentArity.Sharp

/-! Using the distance tail, including the harmless scalar factors. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {ε t R H u : ℝ} {m n : ℕ}

lemma absorb_power (hm : 0 < m) (hn : 0 < n)
    (he : 0 < ε) (hu : ε ≤ 1/2) (hev : 2*(m:ℝ)*ε = 1)
    (ht : 0 ≤ t) (hr : 4*(R+4)^2 ≤ ε^2*(↑(n*m:ℕ):ℝ))
    (hh : 0 ≤ H) (hR : 0 ≤ R) (hp : 0 ≤ u)
    (hw : u ≤ H * (R + (4 + (1+ε) * √t))^m) :
    (u^2)^n ≤ ((256 * H)^(2*n)*(n*m).factorial) * exp ((1-ε)*t) := by
  have hi := Nat.mul_pos hn hm
  let c := center (n*m) ε t
  have ha : 0 < c := center_pos hi
  have hv : u ≤ (256 * H) * √c ^ m := by
    refine hw.trans ?_
    have hs := center_shift hi he hu ht hr
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs m) hh).trans ?_
    rw [mul_pow,← mul_assoc,mul_comm H]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (shift_power hm hev) hh) (by positivity)
  refine (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hp hv 2) n).trans ?_
  rw [mul_pow,pow_right_comm _ m 2,sq_sqrt ha.le,mul_pow,← pow_mul,← pow_mul,
    mul_comm m n,mul_assoc]
  exact mul_le_mul_of_nonneg_left (center_pow hi) (by positivity)

lemma extra_cost (hm : 0 < m) (hn : m ≤ n) : 4*(m:ℝ) ≤ ((4:ℝ)^n)^2 := by
  have hs : (m:ℝ) ≤ 4^n := by
    have h : (m:ℝ) ≤ 2^n := by exact_mod_cast (hn.trans (Nat.lt_two_pow_self (n := n)).le)
    exact h.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have hu : (4:ℝ) ≤ 4^n := le_self_pow₀ (by norm_num) (by omega)
  rw [sq]
  exact mul_le_mul hu hs (by positivity) (by positivity)

lemma remove_factorial (hm : 0 < m) (hn : m ≤ n) (hh : 0 ≤ H)
    (he : 2*(m:ℝ)*ε = 1)
    (hu : (↑(n*m).factorial:ℝ)/2 * u^2 ≤ ((256 * H)^(2*n)*(n*m).factorial) * (1/ε)) :
    u ≤ (1024 * H)^n := by
  have hp : 0 < ε := pos_of_mul_pos_right (by rw [he]; norm_num) (by positivity)
  rw [show 1/ε = 2*(m:ℝ) from (div_eq_iff hp.ne').mpr he.symm, mul_comm 2 n,pow_mul] at hu
  apply le_of_sq_le_sq _ (by positivity)
  have hw : u^2 ≤ (4*(m:ℝ)) * ((256 * H)^n)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n*m).factorial:ℝ))
    linarith only [hu]
  refine hw.trans ((mul_le_mul_of_nonneg_right (extra_cost hm hn) (sq_nonneg _)).trans
    (le_of_eq ?_))
  rw [← mul_pow,← mul_pow,show 4*(256*H) = 1024*H by ring]

end LogRank.TangentArity.Transport

