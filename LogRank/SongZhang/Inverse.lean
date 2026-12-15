module
public import LogRank.SongZhang.Spectral

/-! Inverse order via the variational formula for a quadratic form. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Mat ι}

lemma left_inv (ha : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)

lemma right_inv (ha : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)

omit [Fintype ι] [DecidableEq ι] in
lemma pd_symm (ha : A.PosDef) : Aᵀ = A := symm_of_psd ha.posSemidef

lemma inv_symm (ha : A.PosDef) : (A⁻¹)ᵀ = A⁻¹ := pd_symm ha.inv

omit [DecidableEq ι] in
lemma quad_sub_vec (h : Aᵀ = A) (v w : ι → ℝ) :
    quad A (v - w) = quad A v + quad A w - 2 * (v ⬝ᵥ (A *ᵥ w)) := by
  rw [quad,quad,quad,mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    mv_dot A w v,h,dotProduct_comm (A *ᵥ w) v]
  ring

lemma quad_inv_opt (h : A.PosDef) (v : ι → ℝ) :
    quad A (A⁻¹ *ᵥ v) = quad A⁻¹ v := by
  rw [quad,mulVec_mulVec,right_inv h,one_mulVec,dotProduct_comm,quad]

lemma quad_inv_max (h : A.PosDef) (v w : ι → ℝ) :
    2 * (w ⬝ᵥ v) - quad A w ≤ quad A⁻¹ v := by
  have hh := quad_nonneg h.posSemidef (w - A⁻¹ *ᵥ v)
  rw [quad_sub_vec (pd_symm h),quad_inv_opt h,mulVec_mulVec,right_inv h,one_mulVec] at hh
  linarith

lemma Dom.inverse (h : Dom A B) (ha : A.PosDef) (hb : B.PosDef) : Dom B⁻¹ A⁻¹ := by
  intro v
  have h1 := quad_inv_max ha v (B⁻¹ *ᵥ v)
  have h2 := h (B⁻¹ *ᵥ v)
  rw [quad_inv_opt hb] at h2
  rw [dotProduct_comm,← quad] at h1
  linarith

lemma inv_root_mul (h : A.PosDef) :
    (root h.posSemidef)⁻¹ * (root h.posSemidef)⁻¹ = A⁻¹ := by
  have hr := root_pd h
  symm
  refine Matrix.inv_eq_right_inv ?_
  calc
    _ = root h.posSemidef * root h.posSemidef *
        ((root h.posSemidef)⁻¹ * (root h.posSemidef)⁻¹) := by rw [root_mul]
    _ = 1 := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (root h.posSemidef) (root h.posSemidef)⁻¹,right_inv hr,
        Matrix.one_mul,right_inv hr]

lemma inv_root_gram (h : A.PosDef) :
    ((root h.posSemidef)⁻¹)ᵀ * (root h.posSemidef)⁻¹ = A⁻¹ := by
  rw [inv_symm (root_pd h),inv_root_mul h]

lemma inv_root_congr (h : A.PosDef) :
    ((root h.posSemidef)⁻¹)ᵀ * A * (root h.posSemidef)⁻¹ = 1 := by
  have hr := root_pd h
  rw [inv_symm hr]
  calc
    _ = (root h.posSemidef)⁻¹ * (root h.posSemidef * root h.posSemidef) *
        (root h.posSemidef)⁻¹ := by rw [root_mul]
    _ = 1 := by
      rw [← Matrix.mul_assoc,left_inv hr,Matrix.one_mul,right_inv hr]

end LogRank.SongZhang.Gram
