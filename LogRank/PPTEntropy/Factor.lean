module
public import LogRank.PPTEntropy.Gram

/-! A factor with orthogonal columns for arbitrary complex states. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

namespace State

variable (G : State I)

/-- Eigenvalue-weighted columns. No inverse is taken. -/
def factor := G.basisM * diagonal (fun i => (√(G.eig i):ℂ))

lemma sqrt_diag :
    let P := diagonal (fun i => (√(G.eig i):ℂ))
    Pᴴ = P ∧ P * P = diagonal (fun i => (G.eig i:ℂ)) := by
  constructor
  · rw [diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (G.eig_nonneg i)]

lemma factor_left : G.factorᴴ * G.factor = diagonal (fun i => (G.eig i:ℂ)) := by
  rw [factor,conjTranspose_mul,G.sqrt_diag.1,Matrix.mul_assoc,← Matrix.mul_assoc G.basisMᴴ,
    G.left,Matrix.one_mul,G.sqrt_diag.2]

lemma factor_right : G.factor * G.factorᴴ = G.A := by
  rw [factor,conjTranspose_mul,G.sqrt_diag.1,← Matrix.mul_assoc,
    Matrix.mul_assoc G.basisM,G.sqrt_diag.2]
  exact G.spectral

lemma factor_cols (i : I) : ∑ j, ‖G.factor j i‖^2 = G.eig i := by
  have he := congrArg (fun T : Mat I => T i i) G.factor_left
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,diagonal_apply_eq] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← he]
  simp only [Complex.sq_norm,← Complex.mul_conj,mul_comm]

lemma factor_rows (i j : I) :
    ∑ k, conj (G.factor i k) * G.factor j k = G.A j i := by
  rw [← G.factor_right,Matrix.mul_apply]
  simp only [conjTranspose_apply,Complex.star_def,mul_comm]

end State

end LogRank.PPT
