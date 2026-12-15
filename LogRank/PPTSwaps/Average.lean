module
public import LogRank.PPTTwins.Main
public import LogRank.PPTSample.Chains

/-! Averaging witness scores over ordered injections. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Swaps
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {A X I J : Type} {B R S : X → Type}

lemma abs_mean {Y : Type} [Fintype Y] (μ : Law Y) (f D : Y → ℝ) (c : ℝ)
    (h : ∀ y, |c - f y| ≤ D y) : |c - μ.E f| ≤ μ.E D := by
  have hh : c - μ.E f = μ.E (fun y => c - f y) := by rw [Law.E_sub,Law.E_const]
  rw [hh]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul,abs_of_nonneg (μ.nn _)]
  exact mul_le_mul_of_nonneg_left (h y) (μ.nn y)

lemma readout_mean {Y : Type} [Fintype Y] [Fintype A] (μ : Law Y) (M : Y → State A)
    (T : Mat A) : readout T (mean μ M).A = μ.E (fun y => readout T (M y).A) := by
  simp only [readout,mean,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,
    Complex.re_sum,Complex.real_smul,Complex.re_ofReal_mul,Law.E]

variable [Fintype A] [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [∀ j, Fintype (B j)] [∀ j, Fintype (R j)]
    [∀ j, DecidableEq (R j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

lemma marginal_mean (G : State (System A B S)) (e : Picks R S) :
    marginal (symmetrize G) e =
      mean (equiprobable (Perms S)) (fun σ => marginal G (permute (fun j => (σ j).symm) e)) := by
  rw [marginal,symmetrize,mean_retain]
  refine congrArg _ (funext fun σ => ?_)
  exact marginal_move G (e := e) (fun j => (σ j).symm) (fun _ _ => rfl)

lemma score_draw (G : State (System A B S)) (e : Picks R S) (T : Mat (System A B R)) :
    readout T (marginal (symmetrize G) e).A =
      (draws e).E (fun a => readout T (marginal G a).A) := by
  rw [marginal_mean,readout_mean,← permutation_symm]

end LogRank.PPT.Swaps
