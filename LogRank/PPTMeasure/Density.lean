module
public import LogRank.PPTBlock.Spec

/-! Scalar analytic weights with zero entries retained on the measured support. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Measure
open Entropy Matrix Finset Block
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq K] [DecidableEq L]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}


def ratio (q r : ℝ) : ℝ := Real.log q - Real.log r

def density (q r : ℝ) (a : ℂ) : ℂ :=
  if 0 < q then Complex.exp (a * (ratio q r : ℂ)) else 0

def slope (q r : ℝ) : ℝ := if 0 < q then ratio q r else 0

def inverse (v : ℝ) (a : ℂ) := Complex.exp (a * ((-Real.log v : ℝ) : ℂ))

variable {q r v : ℝ} {a : ℂ}

lemma density_jet (q r : ℝ) : Jet (density q r) (slope q r) := by
  change Jet (fun a => density q r a) _
  by_cases h : 0 < q
  · simp only [density,slope,ite_eq_left h]
    exact Jet.expo _
  · simp only [density,slope,ite_eq_right h,Complex.ofReal_zero]
    exact Jet.const _

lemma inverse_jet (v : ℝ) : Jet (inverse v) ((-Real.log v : ℝ) : ℂ) :=
  Jet.expo _

lemma slope_mul (hq : 0 ≤ q) (r : ℝ) : q*slope q r = q*ratio q r := by
  rcases hq.eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul]
  · rw [slope,ite_eq_left hp]

lemma density_left (q r : ℝ) (ha : a.re = 0) : ‖density q r a‖ ≤ 1 := by
  unfold density
  split
  · simp [Complex.norm_exp,ha]
  · simp

lemma density_right (hq : 0 ≤ q) (hr : 0 < r) (ha : a.re = 1/2) :
    ‖density q r a‖^2 = q/r := by
  rcases hq.eq_or_lt with he|hp
  · simp [density,← he]
  rw [density,ite_eq_left hp,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.ofReal_re,ha,sq,← Real.exp_add,show
      1/2*ratio q r+1/2*ratio q r = ratio q r by ring,
    ratio,Real.exp_sub,Real.exp_log hp,Real.exp_log hr]

lemma inverse_left (v : ℝ) (ha : a.re = 0) : ‖inverse v a‖ = 1 := by
  simp [inverse,Complex.norm_exp,ha]

lemma inverse_right (hv : 0 < v) (ha : a.re = 1/2) : ‖inverse v a‖^2 = v⁻¹ := by
  rw [inverse,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.ofReal_re,ha,sq,← Real.exp_add,show
      1/2*(-Real.log v)+1/2*(-Real.log v) = -Real.log v by ring,
    Real.exp_neg,Real.exp_log hv]

end LogRank.PPT.Measure
