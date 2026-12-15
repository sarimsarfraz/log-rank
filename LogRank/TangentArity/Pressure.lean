module
public import LogRank.TangentArity.Bucket

/-!
# Entropy of the pinched law

The first absolute moment of the log discrepancy is at most the
single-slot deficit plus ten. Choosing that quantity as the scale of a
two-sided geometric reference costs only its logarithm.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks Matrix Finset Real
open PowersBlocks.Second
open scoped Classical Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (ρ : State (ι × κ))

def slack := log (Fintype.card ι : ℝ) + ρ.marginal.H - ρ.H

def discrepancy (p : Bin κ × (ι × κ)) : ℝ :=
  log (ρ.eigen p.2) + log (Fintype.card ι : ℝ) - log (height p.1)

def bonus (z : Bin κ × (ι × κ)) : ℝ :=
  log (p ρ z) + log (Fintype.card ι : ℝ) - log (height z.1)

lemma log_height_le :
    (p ρ).E (fun z => -log (height z.1)) ≤ ρ.marginal.H := by
  have h := congrArg (fun q : Law (Bin κ) => q.E fun j => -log (height j)) (first_law ρ)
  rw [Law.E_push,Law.E_push] at h
  rw [h, State.H_spectrum,Law.H,← Law.E_neg]
  refine Law.E_mono _ fun i hi => neg_le_neg (log_le_log hi ?_)
  exact le_height (dimension ρ.marginal) (ρ.marginal.eigen_nonneg _) (ρ.marginal.spectrum.le_one _)

lemma discrepancy_mean :
    (joint ρ (test ρ)).E (discrepancy ρ) ≤ slack ρ := by
  have h := log_height_le ρ
  rw [Law.E_neg] at h
  unfold discrepancy slack
  rw [Law.E_sub,Law.E_add,Law.E_const,joint_snd ρ (test ρ) (fun i => log (ρ.eigen i)),
    joint_fst ρ (test ρ) (fun j => log (height j))]
  change ρ.spectrum.E (fun i => log (ρ.spectrum i)) + _ -
    (p ρ).E (fun j => log (height j.1)) ≤ _
  rw [← neg_neg (ρ.spectrum.E _),← Law.H,← State.H_spectrum]
  linarith only [h]

lemma discrepancy_reverse :
    (joint ρ (test ρ)).E (fun x => exp (-discrepancy ρ x)) ≤ 5 := by
  unfold Law.E
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (height_total ρ)
  refine sum_le_sum fun j _ => ?_
  rw [← joint_trace ρ (test ρ),mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hw := height_pos (dimension ρ.marginal) j
  have hi := Nat.cast_pos (α := ℝ) |>.mpr (dimension_first ρ)
  have hq := quad_nonneg (((test ρ).contractive j).1) (ρ.U.col i)
  rw [joint_eq]
  rcases (ρ.eigen_nonneg i).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
    exact mul_nonneg (by positivity) hq
  unfold discrepancy
  dsimp only
  rw [neg_sub,exp_sub,exp_add,exp_log h,exp_log hi,exp_log hw]
  exact le_of_eq (by field_simp)

lemma discrepancy_abs :
    (joint ρ (test ρ)).E (fun x => |discrepancy ρ x|) ≤ slack ρ + 10 := by
  have h : (joint ρ (test ρ)).E (fun x => |discrepancy ρ x|) ≤
      (joint ρ (test ρ)).E (fun x => discrepancy ρ x + 2*exp (-discrepancy ρ x)) :=
    Law.E_mono _ fun x _ => abs_le.mpr (by
      constructor <;> linarith only [add_one_le_exp (-discrepancy ρ x),exp_pos (-discrepancy ρ x)])
  rw [Law.E_add,Law.E_mul_left] at h
  linarith only [h,discrepancy_mean ρ,discrepancy_reverse ρ]

lemma entropy_cost {L : ℝ} (hL : 0 < L) (hs : slack ρ + 10 ≤ L) :
    (p ρ).H ≤ ρ.H + log (2*(L+1)) + 1 := by
  let x (i : ι × κ) := log (ρ.eigen i) + log (Fintype.card ι:ℝ) + log (Fintype.card κ:ℝ)
  have he : (fun z : Bin κ × (ι × κ) => |(z.1.val:ℝ)-x z.2|) =
      fun z => |discrepancy ρ z| := by
    funext z
    unfold discrepancy x
    rw [log_height (dimension ρ.marginal),abs_sub_comm]
    congr 1
    ring
  have h := joint_geometric ρ (test ρ) x hL
  rw [he] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left ((discrepancy_abs ρ).trans hs)
    (by positivity : 0 ≤ 1/L)).trans_eq (div_mul_cancel₀ _ hL.ne')

theorem pricing {L : ℝ} (hL : 0 < L) (hs : slack ρ + 10 ≤ L) :
    slack ρ ≤ (p ρ).E (bonus ρ) + log (2*(L+1)) + 3 := by
  have h := entropy_cost ρ hL hs
  rw [Law.H] at h
  unfold bonus slack
  rw [Law.E_sub,Law.E_add,Law.E_const]
  linarith only [h,Second.entropy_le ρ]

end LogRank.TangentArity

