module
public import LogRank.PPTLinear.Relative

/-!
# Divergence estimates for a pair of faithful quantum states
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {J : Type} [Fintype J] [DecidableEq J]

lemma quadratic_eq {A B : State J} (hB : B.A.PosDef) :
    quadratic B (A.A-B.A) =
      ∑ i, ∑ j, overlap A B i j * ((A.eig i-B.eig j)^2 / B.eig j) := by
  have hinv : IsUnit B.A.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hc : (A.A * A.A * B.A⁻¹).trace.re =
      ∑ i, ∑ j, overlap A B i j * ((A.eig i)^2 * (B.eig j)⁻¹) := by
    have hu : A.A * A.A = A.op (fun t => ((t^2:ℝ):ℂ)) := by
      rw [← A.spectral,A.op_mul]
      simp only [sq,Complex.ofReal_mul]
    rw [hu,inverse_op hB]
    exact cross A B (fun t => t^2) (fun t => t⁻¹)
  have he : quadratic B (A.A-B.A) = (A.A * A.A * B.A⁻¹).trace.re - 1 := by
    rw [quadratic,sq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sub,
      Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc B.A⁻¹ B.A,
      ← Matrix.mul_assoc B.A⁻¹ B.A,Matrix.nonsing_inv_mul _ hinv,Matrix.one_mul,Matrix.one_mul,
      ← Matrix.mul_assoc B.A⁻¹ A.A B.A,trace_sub,trace_sub,trace_sub,trace_mul_cycle B.A⁻¹,
      Matrix.mul_nonsing_inv _ hinv,Matrix.one_mul,A.tr,B.tr,
      trace_mul_comm B.A⁻¹,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.one_re]
    ring
  have hs : ∑ i, ∑ j, overlap A B i j * A.eig i = 1 := by
    simp only [← Finset.sum_mul,rows,one_mul,A.eig_sum]
  have ht : ∑ i, ∑ j, overlap A B i j * B.eig j = 1 := by
    rw [sum_comm]
    simp only [← Finset.sum_mul,cols,one_mul,B.eig_sum]
  have hd (i j : J) : (A.eig i - B.eig j)^2/B.eig j =
      (A.eig i)^2 * (B.eig j)⁻¹ - A.eig i - A.eig i + B.eig j := by
    have hh := B.eig_pos hB j
    field_simp
    ring
  rw [he, hc]
  simp only [hd,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,hs,ht]
  ring

lemma rel_le {A B : State J} (hA : A.A.PosDef) (hB : B.A.PosDef) :
    rel A B ≤ quadratic B (A.A-B.A) := by
  rw [rel_eq,quadratic_eq hB]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (scalar_bound (A.eig_pos hA i) (B.eig_pos hB j)) (sq_nonneg _)

lemma sym_le {A B : State J} (hA : A.A.PosDef) (hB : B.A.PosDef) :
    rel A B + rel B A ≤ (quadratic B (A.A-B.A) + quadratic A (A.A-B.A))/2 := by
  have he : quadratic A (A.A-B.A) = quadratic A (B.A-A.A) := by
    rw [quadratic,quadratic,← neg_sub,neg_sq]
  rw [he,rel_eq,rel_eq,quadratic_eq hB,quadratic_eq hA]
  rw [sum_comm (f:=fun i j => overlap B A i j *
    (B.eig i * (log (B.eig i) - log (A.eig j)) - B.eig i + A.eig j)),
    sum_comm (f:=fun i j => overlap B A i j * ((B.eig i-A.eig j)^2 / A.eig j))]
  simp only [overlap_swap A B,← sum_add_distrib,Finset.sum_div]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left (log_bound (A.eig_pos hA i) (B.eig_pos hB j))
    (show 0 ≤ overlap A B i j from sq_nonneg _)
  rw [show (B.eig j-A.eig i)^2 = (A.eig i - B.eig j)^2 by ring]
  linarith only [h]

end LogRank.PPT.Linear
