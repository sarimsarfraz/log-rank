module

public import LogRank.SongRegular.Spanning

/-!
# A rank-one contraction of the correction matrix
-/

@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Adaptive
open Entropy Entropy.Law PowersEntropy Matrix Finset Real Gram
open scoped Classical Matrix ComplexOrder

variable {X α ι : Type} [Fintype X] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {a : X → α → ℝ} {p₀ p q : Law X} {R T : Mat α} {ε V : ℝ}

variable {v w z : α → ℝ} {δ : ℝ}

def shrink (R : Mat α) (δ : ℝ) (w : α → ℝ) : Mat α :=
  (1 + δ) • R - (1/2:ℝ) • projector (R *ᵥ w)

omit [DecidableEq α] in
lemma quad_shrink (R : Mat α) (δ : ℝ) (w z : α → ℝ) :
    quad (shrink R δ w) z = (1+δ) * quad R z - (1/2) * ((R *ᵥ w) ⬝ᵥ z)^2 := by
  rw [shrink,quad_sub,quad_smul,quad_smul,quad_projector]

omit [DecidableEq α] in
lemma defect (hR : R.PosDef) (hw : quad R w = 1) (z : α → ℝ) :
    quad R (z - ((R *ᵥ w) ⬝ᵥ z) • w) = quad R z - ((R *ᵥ w) ⬝ᵥ z)^2 := by
  have he : w ⬝ᵥ (R *ᵥ z) = (R *ᵥ w) ⬝ᵥ z := by
    rw [mv_dot,symm_of_psd hR.posSemidef]
  unfold quad at hw ⊢
  rw [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,dotProduct_comm z (R *ᵥ w),
    he,hw]
  ring

omit [DecidableEq α] in
lemma shrink_half (hR : R.PosDef) (hw : quad R w = 1) (hδ : 0 < δ) (z : α → ℝ) :
    quad R z ≤ 2 * quad (shrink R δ w) z := by
  have h := quad_nonneg hR.posSemidef (z - ((R *ᵥ w) ⬝ᵥ z) • w)
  rw [defect hR hw] at h
  rw [quad_shrink]
  linarith only [h,mul_nonneg hδ.le (quad_nonneg hR.posSemidef z)]

omit [DecidableEq α] in
lemma shrink_pd (hR : R.PosDef) (hw : quad R w = 1) (hδ : 0 < δ) :
    (shrink R δ w).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun z hz => ?_
  · rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,shrink,transpose_sub,transpose_smul,
      transpose_smul,symm_of_psd hR.posSemidef,symm_of_psd (posSemidef_projector _)]
  · have hz' : 0 < quad R z := by simpa only [star_trivial,quad] using hR.dotProduct_mulVec_pos hz
    rw [star_trivial]
    change 0 < quad _ _
    linarith only [hz',shrink_half hR hw hδ z]

lemma weighted_sq {x y δ : ℝ} :
    δ * (x+y)^2 ≤ δ * (1+δ) * x^2 + (1+δ) * y^2 := by
  linarith only [sq_nonneg (δ*x - y)]

/- Rows with small component in the selected direction stay in the inner ellipsoid. -/
omit [DecidableEq α] in
lemma shrink_interior (hR : R.PosDef) (hw : quad R w = 1) (hδ : 0 < δ)
    (hv : v ∈ interior R) (hsmall : (v ⬝ᵥ w)^2 ≤ δ/4) :
    v ∈ interior (shrink R δ w) := by
  refine ⟨hv.1,fun z => ?_⟩
  let c := (R *ᵥ w) ⬝ᵥ z
  have h := hv.2 (z - c • w)
  rw [defect hR hw,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
  have hy := weighted_sq (δ := δ) (x := v ⬝ᵥ z - c * (v ⬝ᵥ w)) (y := c * (v ⬝ᵥ w))
  rw [sub_add_cancel,mul_pow c] at hy
  rw [quad_shrink]
  apply le_of_mul_le_mul_left _ hδ
  change δ * (v ⬝ᵥ z)^2 ≤ δ * ((1+δ) * quad R z - (1/2) * c^2)
  change (v ⬝ᵥ z - c * (v ⬝ᵥ w))^2 ≤ quad R z - c^2 at h
  linarith only [hy,mul_le_mul_of_nonneg_left h (show 0 ≤ δ*(1+δ) by positivity),
    mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (1+δ)*c^2 by positivity),
    show 0 ≤ δ*c^2 by positivity,show 0 ≤ δ^2*c^2 by positivity]

omit [DecidableEq α] in
lemma shrink_exterior (hR : R.PosDef) (hw : quad R w = 1) (hδ : 0 < δ)
    (hv : v ∈ exterior R) (halt : v ∈ interior R ∨ v ⬝ᵥ w = 0) :
    v ∈ exterior (shrink R δ w) := by
  refine ⟨hv.1,fun z => ?_⟩
  rcases halt with h|h
  · linarith only [h.2 z,shrink_half hR hw hδ z,sq_nonneg (v ⬝ᵥ z)]
  have ha := hv.2 (z - ((R *ᵥ w) ⬝ᵥ z) • w)
  rw [defect hR hw,dotProduct_sub,dotProduct_smul,h,smul_zero,sub_zero] at ha
  rw [quad_shrink]
  linarith only [ha,mul_nonneg hδ.le (quad_nonneg hR.posSemidef z),sq_nonneg ((R *ᵥ w) ⬝ᵥ z)]

lemma white_right {B : Mat α} (h : T * B * Tᵀ = 1) : Tᵀ * (T * B) = 1 :=
  mul_eq_one_comm.mp h

lemma white_left {B : Mat α} (h : T * B * Tᵀ = 1) : B * Tᵀ * T = 1 :=
  mul_eq_one_comm.mp (show T * (B * Tᵀ) = 1 by rw [← Matrix.mul_assoc,h])

lemma white_pair {B : Mat α} (h : T * B * Tᵀ = 1) (x y : α → ℝ) :
    (T *ᵥ (B *ᵥ x)) ⬝ᵥ (T *ᵥ y) = x ⬝ᵥ y := by
  rw [mv_dot,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,white_right h,one_mulVec]

/-- A direction with little second moment gives a definite decrease at the tangent. -/
lemma Stable.shrink_trace (h : Stable a p₀ p ε V R T) (hw : quad R w = 1)
    (hsmall : quad (second p a) w ≤ 4 * ε) (hδ : 0 < δ)
    (hd : δ * Fintype.card α ≤ 1/100) :
    ε * (T * shrink R δ w * Tᵀ).trace - ε * (T * R * Tᵀ).trace ≤ -(9/100) := by
  have hc := dot_cs (T *ᵥ (cov a p ε R *ᵥ w)) (T *ᵥ (R *ᵥ w))
  rw [white_pair h.white,white_pair h.white] at hc
  change (quad R w)^2 ≤ quad (cov a p ε R) w * _ at hc
  rw [hw,cov,quad_plus,quad_smul,hw] at hc
  have he := mul_le_mul_of_nonneg_right hsmall (dot_nn (T *ᵥ (R *ᵥ w)))
  rw [shrink,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,trace_sub,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,projector,mul_vecMulVec,
    vecMulVec_mul,vecMul_transpose,trace_vecMulVec]
  linarith only [hc,he,(mul_le_mul_of_nonneg_left h.tr_le hδ.le).trans hd]

end LogRank.SongZhang.Adaptive
