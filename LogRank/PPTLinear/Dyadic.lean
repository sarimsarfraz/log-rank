module
public import LogRank.PPTLinear.Midpoint

/-!
# The factor one half by repeated bisection
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology Limit

variable {J : Type} [Fintype J] [DecidableEq J] {τ : State J} {H K : Mat J}
  {A B : ℕ → State J} {δ : ℝ}

lemma rel_sym_limit (ht : τ.A.PosDef) (ha : Perturb τ H A) (hb : Perturb τ K B)
    (hd : 0 < δ) :
    ∀ᶠ n in atTop, rel (A n) (B n) + rel (B n) (A n) ≤
      step n ^ 2 * (quadratic τ (H-K) + δ) := by
  have h : quadratic τ (H-K) < quadratic τ (H-K) + δ := lt_add_of_pos_right _ hd
  filter_upwards [ha,hb,(ha.quadratic_limit ht (H-K)).eventually_lt_const h,
    (hb.quadratic_limit ht (H-K)).eventually_lt_const h] with n h₁ h₂ hx hy
  refine (sym_le h₁.1 h₂.1).trans ?_
  rw [h₁.2,h₂.2,path_diff,quadratic_smul,quadratic_smul]
  linarith only [mul_le_mul_of_nonneg_left hx.le (sq_nonneg (step n)),
    mul_le_mul_of_nonneg_left hy.le (sq_nonneg (step n))]

def coeff (k : ℕ) : ℝ := (1+(1/2:ℝ)^k)/2

lemma coeff_succ (k : ℕ) : coeff (k+1) = coeff k/2 + 1/4 := by
  rw [coeff,coeff,pow_succ]
  ring

lemma coeff_limit : Tendsto coeff atTop (𝓝 (1/2)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change Tendsto (fun n : ℕ => (1+(1/2:ℝ)^n)/2) atTop (𝓝 (1/2))
  simpa only [add_zero] using (h.const_add 1).div_const 2

omit [DecidableEq J] [Fintype J] in
lemma split₁ (H K : Mat J) : H - (1/2:ℝ) • (H+K) = (1/2:ℝ) • (H-K) := by
  rw [sub_eq_iff_eq_add,← smul_add,sub_add_add_cancel,smul_add,← add_smul]
  norm_num

omit [DecidableEq J] [Fintype J] in
lemma split₂ (H K : Mat J) : (1/2:ℝ) • (H+K) - K = (1/2:ℝ) • (H-K) := by
  rw [sub_eq_iff_eq_add,← sub_eq_iff_eq_add',← smul_sub]
  have he : H+K-(H-K) = K+K := by abel
  rw [he,smul_add,← add_smul]
  norm_num

/-- The endpoint bound alone has coefficient one. The symmetric bound on
one half of the interval reduces each successive excess by a factor of two. -/
theorem rel_dyadic (ht : τ.A.PosDef) (ha : Perturb τ H A) (hb : Perturb τ K B)
    (k : ℕ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, rel (A n) (B n) ≤ step n ^ 2 * coeff k * (quadratic τ (H-K) + δ) := by
  induction k generalizing H K A B δ with
  | zero =>
    filter_upwards [ha,hb,(hb.quadratic_limit ht (H-K)).eventually_lt_const
      (lt_add_of_pos_right _ hd)] with n h₁ h₂ hh
    refine (rel_le h₁.1 h₂.1).trans ?_
    rw [h₁.2,h₂.2,path_diff,quadratic_smul,show coeff 0 = 1 by norm_num [coeff],mul_one]
    exact mul_le_mul_of_nonneg_left hh.le (sq_nonneg _)
  | succ k ih =>
    have hm := ha.midpoint hb
    have hd' : 0 < δ/4 := by positivity
    filter_upwards [ih ha hm hd',ih hm hb hd',rel_sym_limit ht hm hb hd'] with n h₁ h₂ h₃
    rw [split₁,quadratic_smul] at h₁
    rw [split₂,quadratic_smul] at h₂ h₃
    rw [rel_mid,coeff_succ]
    linarith only [h₁,h₂,h₃]

end LogRank.PPT.Linear
