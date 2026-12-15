module

public import LogRank.PowersRegular.Spec
public import LogRank.PowersEntropy.Basic

/-!
# Real spectral decompositions and whitening
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- An orthonormal frame, represented by its columns. -/
structure Frame (ι : Type) [Fintype ι] [DecidableEq ι] where
  U : Mat ι
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1

namespace Frame

variable (O : Frame ι) (v w : ι → ℝ)

def matrix : Mat ι := O.U * diagonal v * O.Uᵀ

theorem spectral {A : Mat ι} (hA : A.IsHermitian) :
    ∃ (O : Frame ι) (v : ι → ℝ), A = O.matrix v := by
  let U : Mat ι := hA.eigenvectorUnitary
  have h₁ : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h₂ : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  refine ⟨⟨U,h₁,h₂⟩,hA.eigenvalues,?_⟩
  change A = U * diagonal hA.eigenvalues * Uᵀ
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hA.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)

theorem trans : (O.matrix v)ᵀ = O.matrix v := by
  rw [matrix,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem one : O.matrix (fun _ => 1) = 1 := by
  rw [matrix,diagonal_one,Matrix.mul_one,O.right]

theorem smul (r : ℝ) : r • O.matrix v = O.matrix (fun i => r * v i) := by
  change r • O.matrix v = O.matrix (r • v)
  rw [matrix,matrix,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem add : O.matrix v + O.matrix w = O.matrix (fun i => v i + w i) := by
  rw [matrix,matrix,matrix,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]

theorem sub : O.matrix v - O.matrix w = O.matrix (fun i => v i - w i) := by
  rw [matrix,matrix,matrix,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]

theorem mul : O.matrix v * O.matrix w = O.matrix (fun i => v i * w i) := by
  simp only [matrix,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (O.U * diagonal v),O.left,Matrix.mul_one,Matrix.mul_assoc O.U,
    diagonal_mul_diagonal]

theorem trace : (O.matrix v).trace = ∑ i, v i := by
  rw [matrix,trace_mul_cycle,O.left,Matrix.one_mul,trace_diagonal]

theorem det : (O.matrix v).det = ∏ i, v i := by
  have hd := congrArg Matrix.det O.right
  rw [det_mul,det_one] at hd
  rw [matrix,det_mul,det_mul,mul_right_comm,hd,one_mul,det_diagonal]

theorem psd : (O.matrix v).PosSemidef ↔ ∀ i, 0 ≤ v i := by
  constructor
  · intro h
    have hh := h.conjTranspose_mul_mul_same O.U
    rw [conjTranspose_eq_transpose_of_trivial,matrix,← Matrix.mul_assoc,← Matrix.mul_assoc,
      O.left,Matrix.one_mul,Matrix.mul_assoc,O.left,Matrix.mul_one] at hh
    exact posSemidef_diagonal_iff.mp hh
  intro h
  rw [matrix,← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_diagonal_iff.mpr h).mul_mul_conjTranspose_same _

theorem pd : (O.matrix v).PosDef ↔ ∀ i, 0 < v i := by
  constructor
  · intro h
    have hh := h.det_pos
    rw [O.det] at hh
    exact fun i => lt_of_le_of_ne ((O.psd v).mp h.posSemidef i)
      fun he => hh.ne' (prod_eq_zero (mem_univ i) he.symm)
  intro h
  exact ((O.psd v).mpr (fun i => (h i).le)).posDef_iff_det_ne_zero.mpr
    (by rw [O.det]; exact (prod_pos (fun i _ => h i)).ne')

theorem logdet (h : ∀ i, 0 < v i) : log (O.matrix v).det = ∑ i, log (v i) := by
  rw [O.det,log_prod (fun i _ => (h i).ne')]

end Frame

theorem factor_psd {A : Mat ι} (hA : A.PosSemidef) :
    ∃ T : Mat ι, T*Tᵀ = A := by
  obtain ⟨O,v,rfl⟩ := Frame.spectral hA.isHermitian
  refine ⟨O.matrix (fun i => √(v i)),?_⟩
  rw [O.trans,O.mul]
  exact congrArg O.matrix (funext fun i => mul_self_sqrt ((O.psd v).mp hA i))

theorem whiten {B : Mat ι} (hB : B.PosDef) : ∃ T : Mat ι, T*B*Tᵀ = 1 := by
  obtain ⟨O,v,rfl⟩ := Frame.spectral hB.isHermitian
  refine ⟨O.matrix (fun i => √(v i)⁻¹),?_⟩
  rw [O.trans,O.mul,O.mul,← O.one]
  exact congrArg O.matrix (funext fun i => by
    have hi := (O.pd v).mp hB i
    rw [mul_right_comm,mul_self_sqrt (inv_pos.mpr hi).le,inv_mul_cancel₀ hi.ne'])

end LogRank.PowersRegular
