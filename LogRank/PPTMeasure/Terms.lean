module
public import LogRank.PPTMeasure.Derivative

/-! The three entropy terms in the derivative of the block comparison. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Measure
open Entropy Matrix Finset Block
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq K] [DecidableEq L]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}


lemma quad_entry (w : ℝ) (a : ℂ) : (conj a * ((w:ℂ) * a)).re = ‖a‖^2 * w := by
  rw [mul_comm (w:ℂ),← mul_assoc,mul_comm (conj a),Complex.mul_conj,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.sq_norm]

lemma measured_term (μ : Law X) (G : State (X × K)) (z : ℂ) (x : X) :
    ((col G z x)ᴴ * logObserved μ G z x * col G z x).trace.re =
      ∑ y, weight G z x y * (Real.log (weight G z x y) - Real.log (μ x * μ y)) := by
  rw [Matrix.mul_assoc,← hs,hs_eq]
  simp only [Complex.re_sum,Fintype.sum_prod_type,logObserved,diagonal_mul,quad_entry]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [← Finset.sum_mul]
  exact slope_mul (weight_nn G z x y) _

variable {z a : ℂ} (h : Good μ p G) (hz : z.re = 1/2)
include h hz

lemma conditional_term (x : X) :
    (cost (p x) * ((col G z x)ᴴ * col G z x)).trace.re = μ x * (p x).H := by
  rw [columns h hz,cost,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum,
    Law.H,Law.E,mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_mul,Complex.ofReal_re]
  ring

lemma state_term :
    ∑ x, ((col G z x)ᴴ * G.logM * col G z x).trace.re = -G.H := by
  simp_rw [trace_mul_cycle (col G z _)ᴴ]
  rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,all_columns h hz,G.trace_log,
    Complex.neg_re,Complex.ofReal_re]

lemma derivative_sum :
    ∑ x, (delta μ p G z x).re =
      μ.E (fun x => (p x).H) +
        (∑ x, ∑ y, weight G z x y * (Real.log (weight G z x y) - Real.log (μ x * μ y))) -
        G.H := by
  simp only [delta,Complex.add_re,conditional_term h hz,measured_term,
    sum_add_distrib,state_term h hz,Law.E,sub_eq_add_neg]

end LogRank.PPT.Measure
