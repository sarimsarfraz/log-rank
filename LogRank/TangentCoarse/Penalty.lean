module
public import LogRank.TangentCoarse.Ranges

/-!
# The optimizer penalty is small even at the maximum degree
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools}

namespace Plan
variable (p : Plan t)

def units := 10^6*((p.J:ℝ)+1)*p.s⁻¹
def linearCost := p.units*p.penalty₀
def coefficient := 100*(p.J:ℝ)^2*p.penalty₀^4

lemma penalty_eq : p.penalty₀ = p.units * log (p.units*p.cap) := by
  unfold penalty₀ penalty units
  rw [show 10^6*((p.J:ℝ)+1)*p.cap/p.s =
    10^6*((p.J:ℝ)+1)*p.s⁻¹*p.cap by ring]
  ring

lemma R_eq : p.R = p.linearCost*p.cap := by
  unfold R linearCost units rangeCost penalty₀
  ring

lemma units_ge : 1 ≤ p.units := by
  have hs := (one_le_inv₀ p.score_pos).mpr (p.score_size.trans (by norm_num))
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp)) hs

lemma penalty_nn : 0 ≤ p.penalty₀ := by
  rw [p.penalty_eq]
  exact mul_nonneg (zero_le_one.trans p.units_ge)
    (log_nonneg (one_le_mul_of_one_le_of_one_le p.units_ge p.cap_one))

lemma linearCost_nn : 0 ≤ p.linearCost :=
  mul_nonneg (zero_le_one.trans p.units_ge) p.penalty_nn

lemma R_nn : 0 ≤ p.R := by
  rw [p.R_eq]
  exact mul_nonneg p.linearCost_nn p.cap_pos.le

end Plan

namespace Factor

lemma units : SmallCost (fun p : Plan t => p.units) :=
  ((cnst _ (by norm_num : (1:ℝ) ≤ 10^6)).mul
    (plan_J.add (cnst _ le_rfl))).mul inverse_score

lemma penalty : SmallCost (fun p : Plan t => p.penalty₀) := by
  have hl : SmallCost (fun p : Plan t => log (p.units*p.cap)) := by
    refine (units.add log_cap).le ?_ (Eventually.of_forall fun p => ?_)
    · filter_upwards [log_cap.ge] with p hp
      exact hp.trans (log_le_log p.cap_pos (le_mul_of_one_le_left p.cap_pos.le p.units_ge))
    · have hh := zero_lt_one.trans_le p.units_ge
      rw [log_mul hh.ne' p.cap_pos.ne']
      linarith only [log_le_sub_one_of_pos hh]
  exact (units.mul hl).agree (Eventually.of_forall fun p => p.penalty_eq.symm)

lemma linearCost : SmallCost (fun p : Plan t => p.linearCost) := units.mul penalty

lemma R : Moderate (fun p : Plan t => p.R) :=
  (linearCost.big.mul cap).agree (Eventually.of_forall fun p => p.R_eq.symm)

lemma coefficient : SmallCost (fun p : Plan t => p.coefficient) :=
  ((cnst _ (by norm_num : (1:ℝ) ≤ 100)).mul (plan_J.pow 2)).mul (penalty.pow 4)

lemma stepCost : Moderate (fun p : Plan t => TangentOptimize.stepCost p.D p.R) :=
  (((cnst _ (by norm_num : (1:ℝ) ≤ 2)).add dim.big).add R).pow _

lemma jump : SmallCost (fun p : Plan t => p.jump) :=
  normalizer.mul ((cnst _ (by norm_num : (1:ℝ) ≤ 2)).add (penalty.pow 2))

lemma complexity : Moderate (fun p : Plan t => p.complexity) :=
  jump.big.mul ((cnst _ le_rfl).add stepCost)

lemma top : SmallCost (fun p : Plan t => p.top) :=
  (cnst _ (by norm_num : (1:ℝ) ≤ 2)).mul
    (jump.power (k := fun p => levels p.D + 1)
      (by simpa only [Nat.cast_add,Nat.cast_one] using
        Poly.plan_levels.small.add (Poly.cnst _ zero_le_one)))

lemma M : Moderate (fun p : Plan t => p.M) :=
  (((cnst _ (by norm_num : (1:ℝ) ≤ 4)).mul
    (complexity.power (k := fun p => levels p.D + 1)
      (by simpa only [Nat.cast_add,Nat.cast_one] using
        Poly.plan_levels.small.big.add (Poly.cnst _ zero_le_one)))).add
          plan_levels.big).add (cnst _ (by norm_num))

lemma prep : Poly (trialBase t) (fun p => prepSize p.K p.D p.M p.β) := by
  have hh : Moderate (fun p : Plan t => 2*p.M/p.β) := by
    simp only [div_eq_mul_inv]
    exact ((cnst _ (by norm_num : (1:ℝ) ≤ 2)).mul M).mul inverse_beta
  exact (((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 2)).add Poly.dim.small.big).add
    Poly.loglog.big).add hh.cost

lemma T : Moderate (fun p : Plan t => p.T) := (prep.pow t.N).exp

lemma one_score : SmallCost (fun p : Plan t => 1/p.s) := by
  simpa only [one_div] using inverse_score (t := t)

lemma one_beta : Moderate (fun p : Plan t => 1/p.β) := by
  simpa only [one_div] using inverse_beta (t := t)

lemma opt : Poly (trialBase t) (fun p => optSize p.K p.D p.J p.cap p.s p.β p.σ) :=
  (((((((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 2)).add Poly.dim.small.big).add
    Poly.plan_J.small.big).add Poly.loglog.big).add cap.cost).add
    one_score.cost.big).add one_beta.cost).add Poly.sigma

end Factor
end LogRank.TangentCoarse

