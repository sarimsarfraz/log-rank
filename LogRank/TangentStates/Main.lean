module
public import LogRank.TangentStates.Comparison
public import LogRank.TangentStates.Tail
public import LogRank.TangentStates.Cauchy
public import LogRank.TangentStates.Moment

/-! A large auxiliary program has no cost in the far positive tail. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

theorem halfMoment_le (a : Signal μ ι) (b : Signal μ κ) :
    halfMoment (a.prod b).ensemble.state (a.independent b).ensemble.state ≤
      √(Fintype.card ι : ℝ) := by
  let R := (a.prod b).ensemble.state
  let P := root R.psd * leftFactor a κ
  let Q := R.A * rightFactor ι b
  have he : halfMoment R (a.independent b).ensemble.state = (Pᵀ * Q).trace := by
    unfold P Q
    rw [moment_trace,recRoot_prod,transpose_mul,root_symm,
      Matrix.mul_assoc (leftFactor a κ)ᵀ,trace_mul_comm (leftFactor a κ)ᵀ]
    simp only [Matrix.mul_assoc]
  rw [he]
  have h := (hs2_cs P Q).trans
    (mul_le_mul (first_cost a b) (second_cost a b) (hs2_nn _) (Nat.cast_nonneg _))
  rw [mul_one] at h
  exact Real.le_sqrt_of_sq_le h

end LogRank.TangentStates
