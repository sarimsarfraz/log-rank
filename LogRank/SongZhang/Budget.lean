module
public import LogRank.SongZhang.Scale

/-! Information and covariance allowances for a descent step. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

structure Budget (r : Scale) where
  C : ℝ
  one : 1 ≤ C
  large : 10^6 * C ≤ r.n

namespace Budget
variable {r : Scale} (b : Budget r)

def information : ℝ := 10^8*b.C*r.k*r.L^4

def allowance : ℝ := 40*b.C*r.n^9/r.M

def limit : ℝ := 100*b.C^2*r.L^3

def coefficient : ℝ := 10^16*b.C^3

lemma pos : 0 < b.C := zero_lt_one.trans_le b.one

lemma bundle : 1 ≤ b.C*r.k*r.L^4 :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le b.one r.k_one) (one_le_pow₀ r.L_one)

lemma base : 1 ≤ b.C^2*r.L^3 :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ b.one) (one_le_pow₀ r.L_one)

lemma information_one : 1 ≤ b.information := by
  unfold information
  linarith [b.bundle]

lemma information_pos : 0 < b.information := zero_lt_one.trans_le b.information_one

lemma allowance_pos : 0 < b.allowance := by
  have := b.pos
  have := r.n_pos
  have := r.M_pos
  unfold allowance
  positivity

lemma coefficient_one : 1 ≤ b.coefficient := by
  unfold coefficient
  linarith [one_le_pow₀ b.one (n := 3)]

lemma column : 1000*r.k*r.L^2 ≤ b.information := by
  have hk := r.k_pos
  have h₁ := pow_le_pow_right₀ r.L_one (by decide : (2:ℕ) ≤ 4)
  have h₂ := le_mul_of_one_le_left hk.le b.one
  have h₃ := mul_le_mul h₂ h₁ (sq_nonneg _) (hk.le.trans h₂)
  unfold information
  linarith [b.bundle]

lemma row {c l x : ℝ} (hc : 0 ≤ c) (hc' : c ≤ b.C*r.t*l)
    (hl : l ≤ r.L) (hx : x ≤ 5) :
    r.L * (c*x) + 2 ≤ b.information := by
  have hC := b.pos
  have hk := r.k_pos
  have hL := r.L_pos
  have ht : 0 ≤ r.t := by linarith [r.t_min]
  have h₁ : c ≤ b.C*(10^7*r.k*r.L^2)*r.L := by
    refine hc'.trans ?_
    have hu := mul_le_mul_of_nonneg_left r.t_max hC.le
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ b.C*r.t)).trans
      (mul_le_mul_of_nonneg_right hu hL.le)
  have h₂ := (mul_le_mul_of_nonneg_left hx hc).trans
    (mul_le_mul_of_nonneg_right h₁ (by norm_num))
  have h₃ := mul_le_mul_of_nonneg_left h₂ hL.le
  unfold information
  linarith [b.bundle]

lemma limit_init {d l F : ℝ} (hd : 1 ≤ d) (hd' : d ≤ r.n) (hl : 0 ≤ l) (hl' : l ≤ r.L)
    (hf : 0 ≤ F) (hf' : F ≤ b.C*d*l^2) :
    4*(b.C*l^2)*log (1+F) + 1 ≤ b.limit := by
  have hC := b.pos
  have hL := r.L_pos
  have hn := r.n_pos
  have h₁ : F ≤ b.C*r.n*(2*r.n)^2 :=
    hf'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd' hC.le)
      (pow_le_pow_left₀ hl (hl'.trans r.L_upper) _) (sq_nonneg _) (by positivity))
  have h₂ : 1 ≤ b.C*r.n*(2*r.n)^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le b.one r.n_one)
    (one_le_pow₀ (by linarith [r.n_one]))
  have h₃ : 1 + F ≤ b.C*(2*r.n)^3 := by linarith
  have h₄ := log_le_log (by linarith : 0 < 1+F) h₃
  rw [log_mul hC.ne' (by positivity),log_pow] at h₄
  change log (1+F) ≤ log b.C + (3:ℕ)*r.L at h₄
  push_cast at h₄
  have h₅ : log (1+F) ≤ 4*b.C*r.L := by
    linarith [log_le_sub_one_of_pos hC,
      le_mul_of_one_le_right hC.le r.L_one,
      le_mul_of_one_le_left hL.le b.one]
  have h₆ := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 4*(b.C*l^2))
  have h₇ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hl' 2)
    (show 0 ≤ b.C^2*r.L by positivity)
  unfold limit
  linarith [b.base]

lemma trace_total : b.limit * b.allowance ≤ 1 := by
  have hn := r.n_pos
  have hC := b.pos
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.L_pos.le r.L_upper 3)
    (show 0 ≤ b.C^3*r.n^9 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b.large 3)
    (show 0 ≤ r.n^12 by positivity)
  have h₃ := pow_le_pow_right₀ r.n_one (by decide : (15:ℕ) ≤ 16)
  unfold limit allowance Scale.M
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  linarith [show 0 ≤ b.C^3*r.n^12 by positivity]

lemma total {V : ℝ} (hv : V ≤ b.limit * b.information) :
    100*(1+V) ≤ b.coefficient * r.n^(1/3:ℝ) * r.L^7 := by
  have h₁ := mul_le_mul b.base b.bundle zero_le_one (zero_le_one.trans b.base)
  unfold limit information at hv
  unfold coefficient
  change _ ≤ 10^16*b.C^3 * (r.n^(1/3:ℝ)) * r.L^7
  have e : r.n^(1/3:ℝ) = r.k/1000 := by unfold Scale.k; ring
  rw [e]
  linarith

end Budget
end LogRank.SongZhang.Gram
