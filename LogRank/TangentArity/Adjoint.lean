module
public import LogRank.TangentArity.SpectralCut

/-! Transposing the coefficient of a pencil over just its second input. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X I Z W : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype W]
  {μ : Law X} {t d b R : ℝ} {a : Signal μ I}

lemma iso_spread (h : a.ensemble.Isotropic 2) :
    Spread μ a.v (2/(Fintype.card I:ℝ)) := by
  rw [spread_iff]
  intro v
  rw [quad_smul,quad_one,div_mul_eq_mul_div]
  exact a.ensemble.iso_quad h _

lemma op_of_gram [DecidableEq W] {A : Matrix Z W ℝ} (h : Dom (Aᵀ*A) (t • (1:Mat W))) (hr : 0 ≤ R)
    (ht : t ≤ R^2) : Op A R := by
  refine ⟨hr,fun w => ?_⟩
  rw [vnorm_iff (mul_nonneg hr (vnorm_nn _)),mul_pow,vnorm_sq,← quad_gram]
  exact (h w).trans (by rw [quad_smul,quad_one]; exact mul_le_mul_of_nonneg_right ht (dot_nn _))

def reflect (A : Matrix Z (I × W) ℝ) : Matrix W (I × Z) ℝ :=
  Matrix.of fun w iz => A iz.2 (iz.1,w)

variable (A : Matrix Z (I × W) ℝ)

omit [Fintype W] in
lemma reflect_gram : reflect A * (reflect A)ᵀ = ptr (Aᵀ*A) := by
  ext i j
  simp only [reflect,ptr,Matrix.mul_apply,of_apply,Fintype.sum_prod_type,transpose_apply]

omit [Fintype W] in
lemma reflect_act (v : I → ℝ) (z : Z → ℝ) :
    reflect A *ᵥ prodVec v z = (asMat (Aᵀ *ᵥ z))ᵀ *ᵥ v := by
  ext i
  simp only [mulVec_apply,dotProduct,Matrix.row_apply,reflect,prodVec,Fintype.sum_prod_type,
    transpose_apply,asMat,of_apply,Finset.sum_mul]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma reflect_slice (v : I → ℝ) :
    ScaleModel.slice (reflect A) v = (ScaleModel.slice A v)ᵀ := by
  ext i j
  rw [slice_entry,transpose_apply,slice_entry]
  rfl

variable {A}

lemma reflect_op [DecidableEq W] (h : Dom (ptr (Aᵀ*A)) (t • (1:Mat W))) (hr : 0 ≤ R)
    (ht : t ≤ R^2) : Op (reflect A) R := by
  rw [← transpose_transpose (reflect A)]
  apply Op.transpose
  exact op_of_gram (by rwa [transpose_transpose,reflect_gram]) hr ht

lemma reflect_scaled [DecidableEq W] (h : Dom (ptr (Aᵀ*A)) (t • (1:Mat W))) (hd : 0 ≤ d) (hr : 0 ≤ R)
    (ht : d*t ≤ R^2) : Op (√d • reflect A) R := by
  rw [← transpose_transpose (√d • reflect A)]
  apply Op.transpose
  have hu := h.scale hd
  rw [smul_smul] at hu
  apply op_of_gram _ hr ht
  rw [transpose_transpose,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_self_sqrt hd,reflect_gram]
  exact hu

lemma reflect_mean (h : Op A 1) (hs : Spread μ a.v b)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (z : Z → ℝ) :
    μ.E (fun x => vnorm ((√d • reflect A) *ᵥ prodVec (a.v x) z)^2) ≤
      d * b * (z ⬝ᵥ z) := by
  simp only [smul_mulVec,vnorm_scale,abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hd,
    reflect_act,Law.E_mul_left]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hs.image _).trans ?_) hd
  rw [hs2_transpose,asMat_cost]
  exact mul_le_mul_of_nonneg_left (h.transpose.small z) hb

end LogRank.TangentArity.Cut
