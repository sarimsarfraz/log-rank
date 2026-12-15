module
public import LogRank.PPTBlock.Spec
public import LogRank.PPTHilbert.Mass

/-! Column blocks of the rotated square root and their joint weights. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Measure
open Entropy Matrix Finset Block
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq K] [DecidableEq L]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}


def col (G : State (X × K)) (z : ℂ) (x : X) : Matrix (X × K) K ℂ :=
  Matrix.of fun i k => G.cp z i (x,k)

variable {z : ℂ}

lemma weight_nn (G : State (X × K)) (z : ℂ) (x y : X) : 0 ≤ weight G z x y := by
  unfold weight
  positivity

lemma entry_zero {x y : X} (h : ¬ 0 < weight G z x y) (k l : K) :
    col G z x (y,l) k = 0 := by
  have hh : ‖G.cp z (y,l) (x,k)‖^2 ≤ weight G z x y := by
    unfold weight
    exact (single_le_sum (f := fun m => ‖G.cp z (y,m) (x,k)‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ l)).trans
        (single_le_sum (f := fun j => ∑ m, ‖G.cp z (y,m) (x,j)‖^2)
          (fun _ _ => by positivity) (mem_univ k))
  have h' := hh.trans (le_of_not_gt h)
  exact norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq
    (h'.trans_eq (by norm_num)) (by norm_num)) (norm_nonneg _))

lemma half (hz : z.re = 1/2) : z + conj z = 1 := by
  rw [Complex.add_conj,hz]
  norm_num

variable (h : Good μ p G) (hz : z.re = 1/2)
include h hz

lemma columns (x : X) :
    (col G z x)ᴴ * col G z x = diagonal (fun k => ((μ x * p x k : ℝ) : ℂ)) := by
  ext k l
  change ((G.cp z)ᴴ * G.cp z) (x,k) (x,l) = _
  rw [G.cp_adj,G.cp_full h.pd _ _ ((add_comm _ _).trans (half hz)),h.block,diagonal_apply]

lemma all_columns : ∑ x, col G z x * (col G z x)ᴴ = G.A := by
  rw [← join_mul]
  exact (congrArg (G.cp z * ·) (G.cp_adj z)).trans (G.cp_full h.pd _ _ (half hz))

lemma unit_col (x : X) : hs (col G z x) (col G z x) = μ x := by
  rw [hs,columns h hz,trace_diagonal,← Complex.ofReal_sum,← Finset.mul_sum,
    (p x).total,mul_one]

lemma mass_col (x : X) : mass (col G z x) = μ x := by
  rw [mass,unit_col h hz,Complex.ofReal_re]

lemma weights (x : X) : ∑ y, weight G z x y = μ x := by
  rw [← mass_col h hz x,mass_eq]
  unfold weight
  rw [sum_comm]
  simp only [Fintype.sum_prod_type,col,of_apply]

lemma row_norm (y : X) (l : K) :
    ∑ j, ‖G.cp z (y,l) j‖^2 = μ y * p y l := by
  have e := gram_col (G.cp z)ᴴ (y,l)
  simp only [conjTranspose_conjTranspose,conjTranspose_apply,Complex.star_def,Complex.norm_conj]
    at e
  rw [← e,G.cp_adj,G.cp_full h.pd _ _ (half hz),h.block,ite_eq_left rfl,Complex.ofReal_re]

end LogRank.PPT.Measure
