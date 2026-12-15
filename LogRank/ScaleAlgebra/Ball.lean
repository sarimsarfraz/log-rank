module

public import LogRank.ScaleAlgebra.Sym
public import LogRank.SongZhang.Inverse
public import LogRank.Brouwer.Main
public import Mathlib.Analysis.Matrix.Normed

/-!
# Compact positive Frobenius balls and their extremizers
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J]

/-- Compact convex positive part of the unit Frobenius ball. -/
def coneBall (I : Type) [Fintype I] : Set (Mat I) :=
  {X | X.PosSemidef ∧ fnorm X ≤ 1}

lemma coneBall_nonempty : (coneBall I).Nonempty := by
  refine ⟨0,PosSemidef.zero,?_⟩
  simp [fnorm,hs2]

open scoped Matrix.Norms.Frobenius

lemma fnorm_eq_norm (M : Matrix I J ℝ) : fnorm M = ‖M‖ := by
  simp only [fnorm,hs2,Matrix.frobenius_norm_def,Real.rpow_two,Real.norm_eq_abs,
    sq_abs,Real.sqrt_eq_rpow]

lemma fnorm_zero {M : Matrix I J ℝ} : fnorm M = 0 ↔ M = 0 := by
  rw [fnorm_eq_norm,norm_eq_zero]

lemma fnorm_pos {M : Matrix I J ℝ} : 0 < fnorm M ↔ M ≠ 0 := by
  rw [fnorm_eq_norm,norm_pos_iff]

lemma fnorm_continuous : Continuous (fun X : Matrix I J ℝ => fnorm X) := by
  simp only [fnorm_eq_norm]
  exact continuous_norm

lemma coneBall_compact : IsCompact (coneBall I) := by
  have hc : IsClosed {X : Mat I | X.PosSemidef} := isClosed_setOfPred_posSemidef
  have he : coneBall I = Metric.closedBall 0 1 ∩ {X : Mat I | X.PosSemidef} := by
    ext X
    simp [coneBall,Metric.mem_closedBall,fnorm_eq_norm,and_comm]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right hc

lemma coneBall_convex : Convex ℝ (coneBall I) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨(hX.1.smul ha).add (hY.1.smul hb), (fnorm_add _ _).trans ?_⟩
  rw [fnorm_scale,fnorm_scale,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_of_le_one_right ha hX.2)
    (mul_le_of_le_one_right hb hY.2)).trans_eq hab

lemma fnorm_ip_self (M : Matrix I J ℝ) : ip M M = fnorm M ^ 2 := by
  rw [ip_self,fnorm_sq]

lemma ip_smul (r : ℝ) (M N : Matrix I J ℝ) : ip (r • M) N = r * ip M N := by
  rw [ip,ip,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]

lemma ip_smul_right (r : ℝ) (M N : Matrix I J ℝ) : ip M (r • N) = r * ip M N := by
  rw [ip_comm,ip_smul,ip_comm]

lemma ip_zero (M : Matrix I J ℝ) : ip (0 : Matrix I J ℝ) M = 0 := by simp [ip]

lemma ip_zero_right (M : Matrix I J ℝ) : ip M 0 = 0 := by rw [ip_comm,ip_zero]

lemma ip_nonneg {X Y : Mat I} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ ip X Y := by
  rw [ip,symm_of_psd hx]
  exact psd_pair hx hy

/-- A Frobenius extremizer in the positive cone is proportional to the test. -/
lemma cone_extreme {Z X : Mat I} (hz : Z.PosSemidef) (hx : X ∈ coneBall I)
    (hm : ∀ U ∈ coneBall I, ip U Z ≤ ip X Z) :
    Z = ip X Z • X := by
  by_cases h : Z = 0
  · rw [h,ip_zero_right,zero_smul]
  have hf := fnorm_pos.mpr h
  have hu : (fnorm Z)⁻¹ • Z ∈ coneBall I := by
    refine ⟨hz.smul (by positivity),?_⟩
    rw [fnorm_scale,abs_of_pos (by positivity),inv_mul_cancel₀ hf.ne']
  have he : fnorm Z ≤ ip X Z := by
    have ht := hm _ hu
    rw [ip_smul,fnorm_ip_self,sq,inv_mul_cancel_left₀ hf.ne'] at ht
    exact ht
  have hi : ip X Z = fnorm Z := le_antisymm ((le_abs_self _).trans
    ((ip_bound _ _).trans (mul_le_of_le_one_left hf.le hx.2))) he
  apply sub_eq_zero.mp
  apply fnorm_zero.mp
  have hb : fnorm X ^ 2 ≤ 1 := by
    nlinarith [hx.2,fnorm_nn X]
  have hh := fnorm_nn (Z - ip X Z • X)
  suffices fnorm (Z - ip X Z • X)^2 ≤ 0 by nlinarith
  rw [← fnorm_ip_self,ip_sub,ip_sub_right,ip_sub_right,ip_smul,ip_smul_right,
    ip_smul,ip_smul_right,ip_comm Z X,fnorm_ip_self,fnorm_ip_self,hi]
  nlinarith [mul_le_of_le_one_right (sq_nonneg (fnorm Z)) hb]

lemma ip_pos {X E : Mat I} (hx : X.PosSemidef) (h : X ≠ 0) (he : E.PosDef) :
    0 < ip X E := by
  let R := root hx
  have hr : R * Rᵀ = X := by rw [show Rᵀ = R from root_symm _,root_mul]
  have ht : ip X E = (Rᵀ * E * R).trace := by
    rw [ip,symm_of_psd hx,trace_mul_comm (Rᵀ * E),← Matrix.mul_assoc,hr]
  have hz : ∃ i, R.col i ≠ 0 := by
    by_contra! hh
    have h0 : R = 0 := Matrix.ext_col fun i => hh i
    exact h (by rw [← hr,h0,Matrix.zero_mul])
  obtain ⟨i,hi⟩ := hz
  rw [ht,trace]
  simp only [diag_apply,gram_entry]
  refine sum_pos' (fun k _ => quad_nonneg he.posSemidef _) ⟨i,mem_univ _,?_⟩
  simpa only [star_trivial,quad] using he.dotProduct_mulVec_pos hi

end LogRank.ScaleAlgebra
