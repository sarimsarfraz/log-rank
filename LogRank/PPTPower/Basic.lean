module
public import LogRank.PPTSpec
public import LogRank.Entropy.Gibbs
public import Mathlib.Analysis.Matrix.PosDef

/-! Scalar functional calculus in a fixed orthonormal eigenbasis. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L U V : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L] [Fintype U] [Fintype V]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

namespace State

variable (G : State I)

def basisM : Mat I := G.psd.isHermitian.eigenvectorUnitary
def eig : I → ℝ := G.psd.isHermitian.eigenvalues

def op (f : ℝ → ℂ) : Mat I := G.basisM * diagonal (fun i => f (G.eig i)) * G.basisMᴴ

lemma left : G.basisMᴴ * G.basisM = 1 :=
  Unitary.coe_star_mul_self G.psd.isHermitian.eigenvectorUnitary

lemma right : G.basisM * G.basisMᴴ = 1 :=
  Unitary.coe_mul_star_self G.psd.isHermitian.eigenvectorUnitary

lemma spectral : G.op (fun t => (t:ℂ)) = G.A :=
  (G.psd.isHermitian.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)).symm

lemma op_mul (f g : ℝ → ℂ) : G.op f * G.op g = G.op (fun t => f t * g t) := by
  simp only [op,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G.basisMᴴ,G.left,one_mul,← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]

lemma op_adj (f : ℝ → ℂ) : (G.op f)ᴴ = G.op (fun t => conj (f t)) := by
  simp only [op,conjTranspose_mul,diagonal_conjTranspose,conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rfl

lemma op_one : G.op (fun _ => 1) = 1 := by
  rw [op,diagonal_one,Matrix.mul_one,G.right]

lemma op_trace (f : ℝ → ℂ) : (G.op f).trace = ∑ i, f (G.eig i) := by
  rw [op,trace_mul_cycle,G.left,one_mul,trace_diagonal]

lemma eig_nonneg (i : I) : 0 ≤ G.eig i := G.psd.eigenvalues_nonneg i
lemma eig_pos (h : G.A.PosDef) (i : I) : 0 < G.eig i := h.eigenvalues_pos i

lemma eig_sum : ∑ i, G.eig i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← G.op_trace (fun t => (t:ℂ)),G.spectral,G.tr]

def spectrum : Law I := ⟨G.eig,G.eig_nonneg,G.eig_sum⟩

lemma H_eq : G.H = G.spectrum.H := rfl

lemma H_nn : 0 ≤ G.H := G.spectrum.H_nonneg

lemma H_le : G.H ≤ Real.log (Fintype.card I : ℝ) := by
  simpa only [card_univ,G.H_eq] using G.spectrum.H_le_log_card univ (by simp)

def logM : Mat I := G.op (fun t => Real.log t)

lemma trace_log : (G.A * G.logM).trace = -(G.H : ℂ) := by
  rw [← G.spectral,logM,G.op_mul,G.op_trace]
  simp only [H,Complex.ofReal_neg,neg_neg,Complex.ofReal_sum,Complex.ofReal_mul,eig]

end State

end LogRank.PPT
