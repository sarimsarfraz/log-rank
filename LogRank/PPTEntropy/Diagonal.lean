module
public import LogRank.PPTPower.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Jensen

/-! Comparing spectral and coordinate entropy by scalar Jensen. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

/-- Classical entropy summands, including zero. -/
lemma law_entropy (μ : Law X) : μ.H = ∑ x, negMulLog (μ x) := by
  simp only [Law.H,Law.E,negMulLog_eq_neg,sum_neg_distrib]

omit [DecidableEq I] in
lemma average_entropy (w p : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp : ∀ i, 0 ≤ p i) : ∑ i, w i * negMulLog (p i) ≤ negMulLog (∑ i, w i * p i) :=
  concaveOn_negMulLog.le_map_sum (w := w) (p := p) (fun i _ => hw i) hs (fun i _ => hp i)

omit [DecidableEq I] [Fintype J] in
/-- The squared moduli of an isometry give stochastic columns. -/
lemma cols_sq {M : Matrix I J ℂ} (h : Mᴴ * M = 1) (j : J) :
    ∑ i, ‖M i j‖^2 = 1 := by
  have he := congrArg (fun T : Mat J => T j j) h
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,one_apply_eq] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← he]
  simp only [Complex.sq_norm,← Complex.mul_conj,mul_comm]

omit [DecidableEq J] [Fintype I] in
lemma rows_sq {M : Matrix I J ℂ} (h : M * Mᴴ = 1) (i : I) :
    ∑ j, ‖M i j‖^2 = 1 := by
  have he : (Mᴴ)ᴴ * Mᴴ = 1 := by rw [conjTranspose_conjTranspose,h]
  simpa only [conjTranspose_apply,Complex.star_def,Complex.norm_conj] using cols_sq he i

omit [DecidableEq I] [Fintype I] in
lemma diag_sandwich (M : Matrix I J ℂ) (p : J → ℝ) (i : I) :
    ((M * diagonal (fun j => (p j:ℂ)) * Mᴴ) i i).re = ∑ j, ‖M i j‖^2 * p j := by
  rw [Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,conjTranspose_apply,Complex.star_def,mul_right_comm,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re,Complex.sq_norm]

namespace State
variable (G : State I)

lemma entropy : G.H = ∑ i, negMulLog (G.eig i) := law_entropy G.spectrum

lemma diag_entropy : G.H ≤ ∑ i, negMulLog (G.A i i).re := by
  rw [G.entropy]
  calc
    _ = ∑ i, ∑ j, ‖G.basisM i j‖^2 * negMulLog (G.eig j) := by
      rw [sum_comm]
      simp only [← Finset.sum_mul,cols_sq G.left,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      conv_rhs => rw [← G.spectral,op,diag_sandwich]
      exact average_entropy _ _ (fun _ => sq_nonneg _) (rows_sq G.right i) G.eig_nonneg

end State

end LogRank.PPT
