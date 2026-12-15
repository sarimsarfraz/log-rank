module

public import LogRank.ScaleAlgebra.Homogeneous
public import LogRank.ScaleAlgebra.Wick

/-!
# The symmetric algebra square inequality

The homogeneous bound is `nuclear_tensorSquare`. Homogenizing both
coefficient arrays costs at most the square of a factorial in the final
inequality. The two alphabets are independent, and the columns share a
common finite index type.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open CubeJets
open scoped Classical Matrix

variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I] {n : ℕ}

/-- The graded square inequality, also valid at degree zero. -/
theorem nuclear_square_all {X : Matrix (Graded W n) I ℝ} {Y : Matrix (Graded V n) I ℝ}
    (hX : Symmetric X) (hY : Symmetric Y) :
    ((2:ℝ)^(165*n^2))⁻¹ * nuclear (X * Yᵀ)^2 ≤ nuclear (square X * (square Y)ᵀ) :=
  graded_of_homogeneous hX hY (nuclear_tensorSquare (homog_bisymmetric X Y))

/-- The positive-degree formulation used for the two models. -/
theorem nuclear_square (_hn : 1 ≤ n) {X : Matrix (Graded W n) I ℝ}
    {Y : Matrix (Graded V n) I ℝ} (hX : Symmetric X) (hY : Symmetric Y) :
    ((2:ℝ)^(165*n^2))⁻¹ * nuclear (X * Yᵀ)^2 ≤ nuclear (square X * (square Y)ᵀ) :=
  nuclear_square_all hX hY

#print axioms nuclear_square

end LogRank.ScaleAlgebra
