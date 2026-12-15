module
public import LogRank.TangentArity.Regular

/-! Choosing the external input from a large singular direction. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {Z Y V R : Type} [Fintype Z] [Fintype Y] [Fintype V] [Fintype R]
  {T : Matrix (Z × Y) V ℝ} {v : V → ℝ} {z : Z → ℝ} {δ : ℝ}

def Hit (T : Matrix (Z × Y) V ℝ) (δ : ℝ) (v : V → ℝ) (z : Z → ℝ) : Prop :=
  ∃ (y : Y → ℝ) (t : ℝ), vnorm y ≤ 1 ∧ δ ≤ t ∧ block T v *ᵥ y = t • z

lemma witness (hd : 0 < δ) (h : ¬Op (block T v) δ) :
    ∃ z : Z → ℝ, z ⬝ᵥ z = 1 ∧ Hit T δ v z := by
  have he : ∃ y, vnorm y ≤ 1 ∧ δ < vnorm (block T v *ᵥ y) := by
    by_contra! hn
    refine h ⟨hd.le,fun u => ?_⟩
    obtain ⟨y,hy,he⟩ := unit_direction u
    conv_lhs => rw [he,mulVec_smul,vnorm_scale,abs_of_nonneg (vnorm_nn _),mul_comm]
    exact mul_le_mul_of_nonneg_right (hn y hy) (vnorm_nn _)
  obtain ⟨y,hy,ht⟩ := he
  let w := block T v *ᵥ y
  have hw : 0 < vnorm w := hd.trans ht
  let z := (vnorm w)⁻¹ • w
  have hz : vnorm z = 1 := by
    rw [show z = _ from rfl,vnorm_scale,abs_of_pos (inv_pos.mpr hw),inv_mul_cancel₀ hw.ne']
  refine ⟨z,by rw [← vnorm_sq,hz,one_pow],y,vnorm w,hy,ht.le,?_⟩
  exact (smul_inv_smul₀ hw.ne' w).symm

lemma Hit.detected (h : Hit T δ v z) (hz : z ⬝ᵥ z = 1) :
    δ ≤ vnorm ((block T v)ᵀ *ᵥ z) := by
  obtain ⟨y,t,hy,ht,he⟩ := h
  have hw : z ⬝ᵥ (block T v *ᵥ y) = t := by
    rw [he,dotProduct_smul,smul_eq_mul,hz,mul_one]
  rw [mv_dot] at hw
  rw [← hw] at ht
  exact ht.trans ((le_abs_self _).trans ((dot_bound _ _).trans
    (mul_le_of_le_one_right (vnorm_nn _) hy)))

lemma Hit.success [DecidableEq Z] (h : Hit T δ v z) (hd : 0 < δ) (hz : z ⬝ᵥ z = 1)
    (hv : v ⬝ᵥ v = 1) :
    δ^4 ≤ vnorm (inspect T *ᵥ prodVec z v)^2 := by
  have hp : vnorm (prodVec z v) = 1 := by rw [vnorm_prod,vnorm,vnorm,hz,hv,sqrt_one,one_mul]
  have hw := pow_le_pow_left₀ hd.le (h.detected hz) 2
  rw [inspect_act]
  rw [← detector_dot] at hw
  have he := hw.trans ((le_abs_self _).trans (dot_bound _ _))
  rw [hp,one_mul] at he
  rw [show 4 = 2*2 by norm_num,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) he 2

lemma hs_action (D : Matrix R Y ℝ) {u : Y → ℝ} (hu : vnorm u ≤ 1) :
    vnorm (D *ᵥ u)^2 ≤ hs2 D := by
  rw [vnorm_sq,dot_sq,hs2]
  refine sum_le_sum fun i _ => ?_
  simp only [mulVec_apply,← dot_sq]
  have hv := dot_cs (D i) u
  rw [← vnorm_sq u] at hv
  exact hv.trans (mul_le_of_le_one_right (dot_nn _) (pow_le_one₀ (vnorm_nn _) hu))

lemma Hit.image (h : Hit T δ v z) (hd : 0 < δ) (D : Matrix R Z ℝ) :
    δ^2 * vnorm (D *ᵥ z)^2 ≤ hs2 (D * block T v) := by
  obtain ⟨y,t,hy,ht,he⟩ := h
  have hv := hs_action (D * block T v) hy
  rw [← mulVec_mulVec,he,mulVec_smul,vnorm_scale,mul_pow,sq_abs] at hv
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le ht 2) (sq_nonneg _)).trans hv

end LogRank.TangentArity.Cut

