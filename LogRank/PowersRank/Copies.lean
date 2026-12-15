module

public import LogRank.PowersRank.Spec

/-!
# Tensor products under linear maps and row scaling
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRank
open Entropy PowersEntropy Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} [Fintype X] [Fintype Y]

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
lemma power_map (M : Matrix X Y ℝ) (L : Matrix ι Y ℝ)
    (b : X → ℝ) (N : Matrix X ι ℝ) (h : ∀ x, N x = b x • (L *ᵥ M x)) (m : ℕ) :
    rowPower N m = diagonal (fun x => b x ^ m) * rowPower M m *
      of (fun u v => ∏ i, L (v i) (u i)) := by
  ext x v
  rw [Matrix.mul_apply]
  simp only [diagonal_mul,rowPower,of_apply,h,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct]
  rw [Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Fintype.prod_sum,
    Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_assoc,← Finset.prod_mul_distrib]
  refine congrArg (b x ^ m * ·) (prod_congr rfl fun i _ => mul_comm _ _)

/-- Factor a repeated state through the matrix with repeated states
as its rows. Density normalization and tensor expansion may both
decrease the rank. -/
lemma state_factor (e : Ensemble X ι) (m : ℕ) :
    (e.ρ m).A = (rowPower (of e.s) m)ᵀ * diagonal e.μ.mass * rowPower (of e.s) m := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Ensemble.ρ,Ensemble.state,Ensemble.copies,projector,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,vecMulVec_apply,tensorVec,Matrix.mul_diagonal,
    transpose_apply,rowPower,of_apply]
  refine sum_congr rfl fun x _ => ?_
  ring

theorem copied_rank (M : Matrix X Y ℝ) (e : Ensemble X ι)
    (L : Matrix ι Y ℝ) (h : ∀ x, ∃ b : ℝ, e.s x = b • (L *ᵥ M x)) (m : ℕ) :
    (e.ρ m).A.rank ≤ (rowPower M m).rank := by
  choose b hb using h
  rw [state_factor]
  refine (rank_mul_le_right _ _).trans ?_
  rw [power_map M L b (of e.s) hb m]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end LogRank.PowersRank
