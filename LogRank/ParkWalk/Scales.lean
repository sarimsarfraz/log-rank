module
public import LogRank.ParkWalk.Main

/-! Numerical choices for dyadic walks with hidden entropy small on low-dimensional subgroups. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Scales
variable {L m : ℝ}

lemma power_near (hL : 1 ≤ L) : ∃ n : ℕ, L^40 ≤ (2:ℝ)^n ∧ (2:ℝ)^n ≤ 2*L^40 := by
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near (one_le_pow₀ (n := 40) hL)
    (by norm_num : (1:ℝ) < 2)
  exact ⟨n+1,h₂.le,by rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left h₁ (by norm_num)⟩

lemma coefficient (hL : 1000 ≤ L) (hm : 0 < m) (hu : m ≤ 2*L^40) :
    (149/2)*log m/log (1/(1/L^100000)) ≤ 1/32 := by
  have hl : 1 < L := by linarith
  have hp : 0 < log L := log_pos hl
  have h₁ := log_le_log hm hu
  rw [log_mul (by norm_num) (by positivity),log_pow] at h₁
  rw [one_div_one_div,log_pow,div_le_iff₀ (by positivity)]
  push_cast at *
  linarith only [h₁,log_le_log (show (0:ℝ) < 2 by norm_num)
    (show 2 ≤ L by linarith only [hL]),hp]

lemma size_bound (hL : 1000 ≤ L) {a s : ℝ} (ha : 0 ≤ a)
    (hu : m ≤ 2*L^40) (ha' : a ≤ 32*L^29)
    (hs : 1/L^100000*s ≤ 2*m*a) : s ≤ L^100100 * log 2 := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hc := mul_le_mul (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2 by norm_num))
    ha' ha (by positivity)
  have hh : 2*(2*L^40)*(32*L^29) = 128*L^69 := by ring
  rw [hh] at hc
  rw [one_div,inv_mul_le_iff₀ (by positivity)] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_)
  rw [← mul_assoc, mul_comm (L^100000),mul_assoc,← pow_add]
  have hv : 128 ≤ L^31 * log 2 := by
    have hv' : 1000 ≤ L^31 := hL.trans (le_self_pow₀ hl (by decide))
    linarith only [mul_le_mul hv' Family.half_log (by norm_num)
      (by positivity : 0 ≤ L^31)]
  rw [show 100100 = (100000+69)+31 by decide,pow_add L (100000+69),mul_assoc,mul_comm (128:ℝ)]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

lemma quotient_error (hL : 1000 ≤ L) (hl : L^40 ≤ m) {a : ℝ} (ha : a ≤ L^29) :
    a/m ≤ 1/L^11 := by
  have hp : 0 < L := by linarith
  rw [div_le_div_iff₀ ((by positivity : 0 < L^40).trans_le hl) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans
    (by rw [← pow_add]; exact hl)

end Scales

end LogRank.Park
