module
public import LogRank.TangentArity.Exponential
public import LogRank.TangentArity.Likelihood

/-!
# A strip comparison for two states

The families g carry the matrix coefficients in the two spectral frames.
The shift from the two eigenvalue laws contributes minus half the relative
entropy to the derivative. We need no denominator on a kernel.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open PowersEntropy TangentStates
open scoped Classical Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R Z : State ι)

def ratioSlope (p : ι × ι) := (log (Z.eigen p.2) - log (R.eigen p.1))/2
def entryMass (p : ι × ι) := R.eigen p.1 * overlap R Z p.1 p.2

lemma weights_total :
    ∑ p : ι × ι, R.eigen p.1 * (overlap R Z p.1 p.2)^2 = 1 := by
  simp only [Fintype.sum_prod_type,← weight_eq,DPI.weight_sum]

lemma interpolation_zero (g : (ι × ι) → ℂ → ℂ)
    (h₀ : ∀ i, R.eigen i ≠ 0 → ∀ j, g (i,j) 0 = overlap R Z i j) :
    unshifted (entryMass R Z) g 0 = 1 := by
  have h : (∑ p : ι × ι, ((R.eigen p.1 * (overlap R Z p.1 p.2)^2:ℝ):ℂ)) = 1 :=
    by rw [← Complex.ofReal_sum,weights_total,Complex.ofReal_one]
  refine Eq.trans ?_ h
  unfold unshifted
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  by_cases h : R.eigen i = 0
  · simp [entryMass,h]
  simp only [h₀ i h,entryMass,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma entropy_slope (g : (ι × ι) → ℂ → ℂ)
    (h₀ : ∀ i, R.eigen i ≠ 0 → ∀ j, g (i,j) 0 = overlap R Z i j) :
    ∑ p, (entryMass R Z p : ℂ) * ratioSlope R Z p * g p 0 =
      ((-(R.rel Z)/2 : ℝ):ℂ) := by
  have he : ∑ i, ∑ j, DPI.weight R Z i j * ratioSlope R Z (i,j) = -(R.rel Z)/2 := by
    simp only [ratioSlope,← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,
      DPI.weighted_log_left,DPI.weighted_log_right,State.rel_eq]
    ring
  rw [← he,Complex.ofReal_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [weight_eq]
  by_cases h : R.eigen i = 0
  · simp [entryMass,h]
  simp only [h₀ i h,entryMass,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma slope_weight (hac : R.AC Z) {z : ℂ} (hz : z.re = 1) (p : ι × ι)
    (hr : 0 < R.eigen p.1) (ho : overlap R Z p.1 p.2 ≠ 0) :
    R.eigen p.1 * exp (2*z.re*ratioSlope R Z p) ≤ Z.eigen p.2 := by
  have h₀ : DPI.weight R Z p.1 p.2 ≠ 0 := by
    rw [weight_eq]
    exact mul_ne_zero hr.ne' (pow_ne_zero _ ho)
  have hh := (DPI.weight_pos hac h₀).2
  rw [hz,mul_one,ratioSlope,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    exp_sub,exp_log hh,exp_log hr,mul_div_cancel₀ _ hr.ne']

theorem interpolate (hac : R.AC Z) (g : (ι × ι) → ℂ → ℂ)
    (hg : ∀ i, Strip (g i))
    (h₀ : ∀ i, R.eigen i ≠ 0 → ∀ j, g (i,j) 0 = overlap R Z i j)
    {d : ℂ} (hd : HasDerivAt (unshifted (entryMass R Z) g) d 0)
    {c : ℝ}
    (hl : ∀ z : ℂ, z.re = 0 → ∑ p, R.eigen p.1 * ‖g p z‖^2 ≤ 1)
    (hr : ∀ z : ℂ, z.re = 1 → ∑ p, Z.eigen p.2 * ‖g p z‖^2 ≤ exp (2*c)) :
    2*d.re ≤ R.rel Z + 2*c := by
  let F := shifted (entryMass R Z) (ratioSlope R Z) g
  have hf : Strip F := shifted_regular _ _ _ hg
  have hz : F 0 = 1 := (shifted_zero _ _ _).trans (interpolation_zero R Z g h₀)
  have hs := shifted_derivative _ (ratioSlope R Z) _ hg hd
  rw [entropy_slope R Z g h₀] at hs
  suffices (d+((-(R.rel Z)/2 : ℝ):ℂ)).re ≤ c by
    rw [Complex.add_re,Complex.ofReal_re] at this
    linarith only [this]
  refine hf.derivative_bound hs hz ?_ ?_
  · intro z h
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    refine le_trans ?_ (hl z h)
    exact shifted_cauchy (I := ι × ι) (z := z) (fun p => R.eigen p.1) (fun p => overlap R Z p.1 p.2)
      (ratioSlope R Z) g (fun p => R.eigen_nonneg p.1) (weights_total R Z)
      (b := fun p => R.eigen p.1) (fun p => R.eigen_nonneg p.1) (fun p _ _ => by simp [h])
  · intro z h
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [sq (exp c),← exp_add,← two_mul]
    refine le_trans ?_ (hr z h)
    exact shifted_cauchy (I := ι × ι) (z := z) (fun p => R.eigen p.1) (fun p => overlap R Z p.1 p.2)
      (ratioSlope R Z) g (fun p => R.eigen_nonneg p.1) (weights_total R Z)
      (b := fun p => Z.eigen p.2) (fun p => Z.eigen_nonneg p.2) (slope_weight R Z hac h)

end LogRank.TangentArity

