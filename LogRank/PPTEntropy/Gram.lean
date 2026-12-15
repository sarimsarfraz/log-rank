module
public import LogRank.PPTEntropy.Diagonal

/-! Rectangular factors and entropy without a choice of singular vectors. -/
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

variable (G : State I) (W : State J)

lemma op_basis (f : ℝ → ℂ) :
    G.op f * G.basisM = G.basisM * diagonal (fun i => f (G.eig i)) := by
  rw [op,Matrix.mul_assoc,G.left,Matrix.mul_one]

lemma op_basis' (f : ℝ → ℂ) :
    G.basisMᴴ * G.op f = diagonal (fun i => f (G.eig i)) * G.basisMᴴ := by
  rw [op,← Matrix.mul_assoc,← Matrix.mul_assoc,G.left,Matrix.one_mul]

lemma basis_act : G.A * G.basisM = G.basisM * diagonal (fun i => (G.eig i:ℂ)) := by
  rw [← G.spectral,G.op_basis]

lemma basis_act' : G.basisMᴴ * G.A = diagonal (fun i => (G.eig i:ℂ)) * G.basisMᴴ := by
  rw [← G.spectral,G.op_basis']

lemma basis_diag : G.basisMᴴ * G.A * G.basisM = diagonal (fun i => (G.eig i:ℂ)) := by
  rw [G.basis_act',Matrix.mul_assoc,G.left,Matrix.mul_one]

lemma intertwine {M : Matrix I J ℂ} (h : G.A * M = M * W.A) (f : ℝ → ℂ) :
    G.op f * M = M * W.op f := by
  let N := G.basisMᴴ * M * W.basisM
  have he : diagonal (fun i => (G.eig i:ℂ)) * N =
      N * diagonal (fun j => (W.eig j:ℂ)) := by
    unfold N
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← G.basis_act',
      Matrix.mul_assoc _ G.A,h,Matrix.mul_assoc,Matrix.mul_assoc _ W.A,
      W.basis_act]
    simp only [Matrix.mul_assoc]
  have he' : diagonal (fun i => f (G.eig i)) * N =
      N * diagonal (fun j => f (W.eig j)) := by
    ext i j
    have hv := congrArg (fun P : Matrix I J ℂ => P i j) he
    simp only [diagonal_mul,mul_diagonal,mul_comm (N i j)] at hv ⊢
    by_cases hn : N i j = 0
    · rw [hn,mul_zero,mul_zero]
    rw [Complex.ofReal_injective (mul_right_cancel₀ hn hv)]
  have ht := congrArg (fun P => G.basisM * P * W.basisMᴴ) he'
  unfold N at ht
  simp only [← Matrix.mul_assoc] at ht
  rw [Matrix.mul_assoc _ W.basisM,W.right,G.right] at ht
  simp only [Matrix.mul_one,Matrix.one_mul] at ht
  simpa only [op,← Matrix.mul_assoc] using ht

variable {G W}

lemma gram_entropy {M : Matrix I J ℂ} (h : M * Mᴴ = G.A) (h' : Mᴴ * M = W.A) :
    G.H = W.H := by
  have ht : G.logM * M = M * W.logM := by
    apply G.intertwine W
    rw [← h,← h',Matrix.mul_assoc]
  apply Complex.ofReal_injective
  apply neg_injective
  rw [← G.trace_log,← W.trace_log,← h,← h',trace_mul_cycle,
    ht,trace_mul_cycle]

lemma factor_entropy {M : Matrix I J ℂ} (h : M * Mᴴ = G.A) :
    G.H ≤ ∑ j, negMulLog ((Mᴴ * M) j j).re := by
  let W : State J := ⟨Mᴴ * M,posSemidef_conjTranspose_mul_self M,
    by rw [trace_mul_comm,h,G.tr]⟩
  exact (gram_entropy (W := W) h rfl).trans_le W.diag_entropy

end State

end LogRank.PPT
