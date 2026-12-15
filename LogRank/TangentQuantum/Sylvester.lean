module
public import LogRank.TangentQuantum.Partial
public import LogRank.TangentStates.Clip
public import LogRank.ScaleAlgebra.Pair

/-! Marginal control of a positive contraction via a Sylvester inequality. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


lemma pd_quad {D : Mat Y} (hd : D.PosDef) {v : Y → ℝ} (hv : v ≠ 0) :
    0 < PowersEntropy.quad D v := by
  simpa only [PowersEntropy.quad, star_trivial] using hd.dotProduct_mulVec_pos hv

/-- Test the inequality in each eigenvector of the first factor. -/
lemma sylvester [DecidableEq Y] {F D : Mat Y} {b : ℝ} (hf : F.PosSemidef) (hd : D.PosDef)
    (h : Dom (F*D+D*F) (b • D)) : Dom F ((b/2) • (1 : Mat Y)) := by
  let e := frame hf.isHermitian
  let f := hf.isHermitian.eigenvalues
  have he : e.op f = F := spectral _
  rw [← he, ← e.op_one, e.op_scale]
  refine e.op_dom fun i => ?_
  have hp := pd_quad hd (v := e.U.col i) (fun h0 => by
    have hh := e.col_unit i
    rw [h0, zero_dotProduct] at hh
    exact zero_ne_one hh)
  have hh := (h.compress e.U).entry i
  have hl : e.Uᵀ * (F * D) * e.U = diagonal f * (e.Uᵀ * D * e.U) := by
    rw [← he, ← Matrix.mul_assoc, e.act_op]
    simp only [Matrix.mul_assoc]
  have hr : e.Uᵀ * (D * F) * e.U = e.Uᵀ * D * e.U * diagonal f := by
    rw [← he, Matrix.mul_assoc e.Uᵀ (D * _), Matrix.mul_assoc, e.op_act]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, hl, hr, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, gram_entry] at hh
  rw [mul_one]
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hh]

lemma op_effect [DecidableEq Y] {C : Mat Y} (hc : Contractive C) : Op C 1 := by
  apply Op.of_small
  intro v
  rw [← quad_gram, ← quad_one]
  exact ((effect_sq hc).trans (Dom.of_psd hc.2)) v

/-- A positive solution of C(A+rR)C=A gives both a diffuse output and
a bound for the complementary operator. -/
lemma geometric_clip [DecidableEq Y] {A R : Mat Y} {r : ℝ} (ha : A.PosDef)
    (hr : R.PosSemidef) (hp : 0 < r) :
    ∃ C F : Mat Y, Contractive C ∧ F.PosSemidef ∧
      Dom (r • (C * R * Cᵀ)) A ∧ Dom ((1-C)*(1-C)ᵀ) F ∧ Dom (F*A+A*F) (r • R) := by
  have hd := ha.add_posSemidef (hr.smul hp.le)
  obtain ⟨C,hc,h⟩ := TangentStates.solve hd ha.posSemidef
  have hpd : C.PosDef := by
    apply hc.posDef_iff_isUnit.mpr
    have hh := ha.isUnit
    rw [← h, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hh
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact right_ne_zero_of_mul (isUnit_iff_ne_zero.mp hh)
  have he : Contractive C := by
    refine TangentStates.solve_small hd hc ?_
    rw [h]
    apply Dom.of_psd
    rw [add_sub_cancel_left]
    exact hr.smul hp.le
  let F := C⁻¹ - 1
  have hf : F.PosSemidef := by
    have hh := (Dom.of_psd he.2).inverse hpd PosDef.one
    rw [inv_one] at hh
    exact hh.psd (transpose_one) (inv_symm hpd)
  refine ⟨C,F,he,hf,?_,?_,?_⟩
  · rw [pd_symm hpd]
    have heq := h
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at heq
    apply Dom.of_psd
    rw [← heq, add_sub_cancel_right]
    simpa only [pd_symm hpd] using psd_compress ha.posSemidef C
  · have hh := effect_sq (TangentStates.complement he)
    rw [symm_of_psd (TangentStates.complement he).1] at hh ⊢
    refine hh.trans (fun v => ?_)
    rw [quad_sub, quad_one, show F = C⁻¹ - 1 from rfl, quad_sub, quad_one]
    linarith only [quad_inv_max hpd v v]
  · have hi : (F+1)*A*(F+1) = A+r • R := by
      rw [show F+1 = C⁻¹ from sub_add_cancel _ _]
      conv_lhs => rw [← h]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, left_inv hpd, Matrix.one_mul,
        Matrix.mul_assoc, right_inv hpd, Matrix.mul_one]
    have hi' : F*A*F = r • R - (F*A+A*F) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
        Matrix.add_mul] at hi
      rw [← add_right_inj A, ← add_sub_assoc, ← hi]
      abel
    apply Dom.of_psd
    rw [← hi']
    simpa only [symm_of_psd hf] using psd_compress ha.posSemidef F

end LogRank.TangentQuantum
