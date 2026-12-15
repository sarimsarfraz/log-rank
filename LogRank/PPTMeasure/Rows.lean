module
public import LogRank.PPTMeasure.Diagonals

/-! The squared mass of the weighted matrix on the right edge. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Measure
open Entropy Matrix Finset Block
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq K] [DecidableEq L]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}


variable {z a : ℂ} (h : Good μ p G) (hz : z.re = 1/2)
include h hz

omit hz in
lemma row_weight (ha : a.re = 1/2) (x y : X) :
    ∑ l : K, ∑ j, ‖(observed μ G z x a * G.cp a) (y,l) j‖^2 =
      weight G z x y / μ x := by
  have hp := h.full x
  have hy := h.full y
  simp only [observed,diagonal_mul,norm_mul,mul_pow,← Finset.mul_sum,row_norm h ha,
    density_right (weight_nn _ _ _ _) (mul_pos hp hy) ha,(p y).total,mul_one]
  field_simp

lemma observed_right (ha : a.re = 1/2) (x : X) :
    mass (observed μ G z x a * G.cp a) = 1 := by
  rw [mass_eq,sum_comm,Fintype.sum_prod_type]
  simp only [row_weight h ha x,← Finset.sum_div,weights h hz x,div_self (h.full x).ne']

end LogRank.PPT.Measure
