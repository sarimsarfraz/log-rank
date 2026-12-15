module
public import LogRank.SongOverlap.Metric

/-!
# Finite differences of the ridge trace

The inverse variational inequality gives an exact lower tangent bound
for the drop. A geometric progression of regularization parameters lets
us sum the resulting estimates without a determinant or integral.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram.Ridge
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {D A B : Mat ι} {s t : ℝ}

lemma inverse_drop (ha : A.PosDef) (hb : B.PosDef) :
    Dom (A⁻¹ * (A-B) * A⁻¹) (B⁻¹ - A⁻¹) := by
  intro v
  have hh := quad_inv_max hb v (A⁻¹ *ᵥ v)
  rw [dotProduct_comm,← quad] at hh
  conv_lhs => lhs; lhs; lhs; rw [← inv_symm ha]
  rw [quad_compress,quad_sub,quad_inv_opt ha,quad_sub]
  linarith

lemma trace_drop (hs : 0 < s) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    s * ((reg s A)⁻¹ * (A-B) * (reg s A)⁻¹).trace ≤
      (eff s A).trace - (eff s B).trace := by
  have ht := (inverse_drop (reg_pd hs ha) (reg_pd hs hb)).trace_le
  have he : reg s A - reg s B = A-B := by unfold reg; abel
  rw [he,trace_sub] at ht
  have h₁ := congrArg Matrix.trace (eff_compl hs ha)
  have h₂ := congrArg Matrix.trace (eff_compl hs hb)
  rw [trace_sub,trace_smul,smul_eq_mul] at h₁ h₂
  linarith only [mul_le_mul_of_nonneg_left ht hs.le,h₁,h₂]

def slope (s : ℝ) (A : Mat ι) := eff s A * (1 - eff s A)

lemma push_trace (hs : 0 < s) (J : Matrix X ι ℝ) (Q : Mat ι) :
    s * ((reg s (J*Jᵀ))⁻¹ * (J*Q*Jᵀ) * (reg s (J*Jᵀ))⁻¹).trace =
      (slope s (Jᵀ*J) * Q).trace := by
  have ht := congrArg Matrix.transpose (push_inv hs J)
  rw [transpose_mul,transpose_mul,inv_symm (reg_pd hs (gram_psd _)),
    inv_symm (reg_pd hs (cogram_psd _))] at ht
  let R := (reg s (Jᵀ*J))⁻¹
  calc
    _ = s * ((J*R) * Q * (R*Jᵀ)).trace := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,push_inv hs,Matrix.mul_assoc _ Jᵀ,ht]
    _ = s * (R * (Jᵀ*J) * R * Q).trace := by
      rw [trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [slope,eff_compl hs (gram_psd J),Matrix.mul_smul,Matrix.smul_mul,
        trace_smul,smul_eq_mul]
      rfl

lemma score_drop (hs : 0 < s) (ht : 0 < t) (h : D.PosDef) (J K : Matrix X ι ℝ) :
    (slope s (info h J) * eff t (info h K)).trace ≤
      score s D J - score s (enlarge D t K) J := by
  have ha : (J*D⁻¹*Jᵀ).PosSemidef := by
    simpa only [transpose_transpose] using psd_compress h.inv.posSemidef Jᵀ
  have hb : (J*(enlarge D t K)⁻¹*Jᵀ).PosSemidef := by
    simpa only [transpose_transpose] using psd_compress (enlarge_pd h ht K).inv.posSemidef Jᵀ
  have he := trace_drop hs ha hb
  rw [normal_difference ht h,normal_square h,push_trace hs] at he
  rw [score,score,normal_square h]
  exact he

lemma slope_lo (hs : 0 < s) (ha : A.PosSemidef) :
    Dom (eff s A - eff (2*s) A) (slope s A) := by
  rw [slope,eff_eq hs ha,eff_eq (by positivity : 0 < 2*s) ha,
    ← (frame ha.isHermitian).op_one,Frame.op_sub,Frame.op_sub,Frame.op_mul]
  refine Frame.op_dom _ fun i => ?_
  have hi := spectral_nn ha i
  unfold frac
  field_simp
  nlinarith [mul_nonneg (sq_nonneg s) hi]

lemma slope_top (hs : 0 < s) (ha : A.PosSemidef) (hu : Dom A (s • (1 : Mat ι))) :
    Dom (eff s A) ((2:ℝ) • slope s A) := by
  rw [slope,eff_eq hs ha,← (frame ha.isHermitian).op_one,Frame.op_sub,Frame.op_mul,Frame.op_scale]
  refine Frame.op_dom _ fun i => ?_
  have hi := spectral_nn ha i
  have he := hu ((frame ha.isHermitian).U.col i)
  rw [quad_smul,quad_one,Frame.col_unit] at he
  have h₁ : ha.isHermitian.eigenvalues i ≤ s := by
    have hi := (frame ha.isHermitian).op_basis ha.isHermitian.eigenvalues i
    rw [spectral] at hi
    linarith
  unfold frac
  field_simp
  nlinarith

/-- Count the largest scale twice, absorbing the endpoint of the telescoping sum. -/
def dyadic (D : Mat ι) (J : Matrix X ι ℝ) : ℕ → ℝ → ℝ
  | 0, s => 2 * score s D J
  | m+1, s => score s D J + dyadic D J m (2*s)

lemma dyadic_bounds (h : D.PosDef) (J : Matrix X ι ℝ) (m : ℕ) (hs : 0 < s) :
    (eff s (info h J)).trace ≤ dyadic D J m s ∧
      dyadic D J m s ≤ (m+2:ℝ) * (eff s (info h J)).trace := by
  have ha := info_psd h J
  induction m generalizing s with
  | zero =>
    rw [dyadic,score_eq hs h]
    have h₀ := (eff_psd hs ha).trace_nonneg
    norm_num
    linarith
  | succ m ih =>
    obtain ⟨hl,hu⟩ := ih (by positivity : 0 < 2*s)
    have hn := (eff_psd (by positivity : 0 < 2*s) ha).trace_nonneg
    have hm := (eff_scale hs (show s ≤ 2*s by linarith) ha).trace_le
    rw [dyadic,score_eq hs h,Nat.cast_succ]
    exact ⟨le_add_of_nonneg_right (hn.trans hl),by nlinarith⟩

lemma dyadic_drop (h : D.PosDef) (J K : Matrix X ι ℝ) (m : ℕ) (hs : 0 < s)
    (ht : 0 < t) (hM : Dom (info h J) ((2^m*s : ℝ) • (1 : Mat ι))) :
    (eff s (info h J) * eff t (info h K)).trace ≤
      dyadic D J m s - dyadic (enlarge D t K) J m s := by
  have ha := info_psd h J
  have hb := eff_psd ht (info_psd h K)
  induction m generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at hM
    have he := (slope_top hs ha hM).pair hb
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul] at he
    rw [dyadic,dyadic]
    linarith only [he,score_drop hs ht h J K]
  | succ m ih =>
    rw [show (2:ℝ)^(m+1)*s = 2^m*(2*s) by rw [pow_succ,mul_assoc]] at hM
    have he := (slope_lo hs ha).pair hb
    rw [Matrix.sub_mul,trace_sub] at he
    rw [dyadic,dyadic]
    linarith only [he,score_drop hs ht h J K,ih (by positivity) hM]

end LogRank.SongZhang.Gram.Ridge
