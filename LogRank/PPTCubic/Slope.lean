module
public import LogRank.PPTCubic.Spec

/-!
# Local coordinates for directions near a fixed projective point
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I : Type} [Fintype I] {c u v : I → ℝ} {R : ℝ}

def angle (c u : I → ℝ) := ∑ i, c i * u i

def slope (c u : I → ℝ) := fun i => u i / angle c u - c i

def scaled (c u : I → ℝ) (R : ℝ) := fun i => slope c u i / (2*R)

lemma angle_sq (hc : UnitVec c) (hu : UnitVec u) : (angle c u)^2 ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ c u
  unfold UnitVec at hc hu
  rw [hc,hu,one_mul] at h
  exact h

lemma angle_ne (hR : 0 < R) (hr : R ≤ 1/2) (h : gap u c ≤ R^2) : angle c u ≠ 0 := by
  rw [gap_comm] at h
  change 1 - (angle c u)^2 ≤ R^2 at h
  intro h'
  rw [h'] at h
  nlinarith

lemma slope_norm (hc : UnitVec c) (hu : UnitVec u) (ha : angle c u ≠ 0) :
    ∑ i, slope c u i ^ 2 = 1 / (angle c u)^2 - 1 := by
  have he (i : I) : slope c u i ^ 2 = u i ^ 2 / (angle c u)^2 - 2 * (c i * u i) / angle c u +
      c i ^ 2 := by unfold slope; ring
  unfold UnitVec at hc hu
  simp only [he,sum_add_distrib,sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,hc,hu]
  change 1/(angle c u)^2 - 2*angle c u/angle c u + 1 = _
  rw [mul_div_cancel_right₀ _ ha]
  ring

lemma scaled_unit (hc : UnitVec c) (hu : UnitVec u) (hR : 0 < R) (hr : R ≤ 1/2)
    (h : gap u c ≤ R^2) : ∑ i, scaled c u R i ^ 2 ≤ 1 := by
  have ha := angle_ne hR hr h
  simp only [scaled,div_pow,← Finset.sum_div,slope_norm hc hu ha]
  rw [div_le_iff₀ (by positivity : 0 < (2*R)^2),one_mul,sub_le_iff_le_add,
    div_le_iff₀ (sq_pos_of_ne_zero ha)]
  rw [gap_comm] at h
  change 1 - (angle c u)^2 ≤ R^2 at h
  have hv : 1 ≤ 4 * (angle c u)^2 := by nlinarith
  nlinarith only [h,mul_le_mul_of_nonneg_left hv (sq_nonneg R)]

lemma error_le (hu : UnitVec u) (hv : UnitVec v) (t : ℝ) :
    gap u v ≤ ∑ i, (u i - t*v i)^2 := by
  have he (i : I) : (u i - t*v i)^2 =
      u i^2 - 2*t * (u i * v i) + t^2 * v i^2 := by ring
  unfold UnitVec at hu hv
  simp only [he,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,hu,hv,gap]
  nlinarith only [sq_nonneg (t - ∑ i, u i * v i)]

lemma slope_gap (hc : UnitVec c) (hu : UnitVec u) (hv : UnitVec v)
    (ha : angle c u ≠ 0) (hb : angle c v ≠ 0) :
    gap u v ≤ ∑ i, (slope c u i - slope c v i)^2 := by
  have h := error_le hu hv (angle c u / angle c v)
  have he (i : I) : u i - angle c u / angle c v * v i =
      angle c u * (slope c u i - slope c v i) := by
    unfold slope
    field_simp
    ring
  simp only [he,mul_pow,← Finset.mul_sum] at h
  exact h.trans (mul_le_of_le_one_left (by positivity) (angle_sq hc hu))

lemma scaled_gap (hc : UnitVec c) (hu : UnitVec u) (hv : UnitVec v)
    (hR : 0 < R) (hr : R ≤ 1/2) (h1 : gap u c ≤ R^2) (h2 : gap v c ≤ R^2)
    (hsep : R^2/16 ≤ gap u v) : 1/64 ≤ ∑ i, (scaled c u R i - scaled c v R i)^2 := by
  have h := hsep.trans (slope_gap hc hu hv (angle_ne hR hr h1) (angle_ne hR hr h2))
  simp only [scaled,← sub_div,div_pow,← Finset.sum_div]
  rw [le_div_iff₀ (by positivity : 0 < (2*R)^2)]
  linarith only [h]

end LogRank.PPT.Cubic
