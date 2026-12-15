module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import LogRank.TangentShift.Spec
public import LogRank.TangentStates.Dyadic

/-! Deviation from the old mean after a bounded change of density. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
  {K a σ : ℝ} {v : X → V → ℝ}

variable {g f h : X → ℝ} {L r t : ℝ}

def dev (μ : Law X) (g : X → ℝ) (x : X) := |g x - μ.E g|

lemma gaussian_dyadic {r : ℝ} (hr : 4 ≤ r) : exp 1 * (2 * exp (-(r^2))) ≤ 4/r^2 := by
  have hp : 0 < r := by linarith
  have he : 3*r^2 ≤ 2*exp (r^2) := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ r^2/2)
      (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)) 2
    rw [sq (exp _),← exp_add,add_halves] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hr 2) (sq_nonneg r),sq_nonneg r]
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
  nlinarith only [he,mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (sq_nonneg r),sq_nonneg r]

lemma dev_tail (hg : Tails μ K a g) (hn : Change μ ν 1) (ht : 0 < t) :
    ν.prob (fun x => t < dev μ g x) ≤ exp 1 * (2 * exp (-(K^a) * t^2)) :=
  (hn.prob _).trans (mul_le_mul_of_nonneg_left (hg t ht) (exp_pos _).le)

lemma mean_dev (hk : 0 < K) (hg : Tails μ K a g) (hn : Change μ ν 1) :
    ν.E (dev μ g) ≤ 8/√(K^a) := by
  have hp : 0 < K^a := by positivity
  have hs := sqrt_pos_of_pos hp
  rw [le_div_iff₀ hs,mul_comm,← Law.E_mul_left,show (8:ℝ) = 2*4 by norm_num]
  apply TangentStates.dyadic (by norm_num)
  intro r hr
  have hr' : 0 < r := by linarith
  simp_rw [← div_lt_iff₀' hs]
  refine (dev_tail hg hn (div_pos hr' hs)).trans ?_
  rw [neg_mul,div_pow,sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']
  exact gaussian_dyadic hr

end LogRank.TangentShift
