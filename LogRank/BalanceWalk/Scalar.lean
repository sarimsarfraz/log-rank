module
public import LogRank.BalanceWalk.Average

/-!
# A pointwise estimate for square-root coefficients

When the entropy loss x is at most one, undoing it in an amplitude
costs a factor at most two. Large x is charged directly to the loss,
using the separate bound on a two-letter insertion. Thus the large
factor exp L multiplies only the decoder error.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceWalk
open Real

lemma square_exp (z : ℝ) : exp (z/2)^2 = exp z := by
  rw [exp_half,sq_sqrt (exp_pos _).le]

lemma scalar_error {s v h x z L : ℝ} (hh : 0 ≤ h) (hx : 0 ≤ x) (hl : 0 ≤ L)
    (hs : s^2 ≤ 4*h) (hv : v^2 ≤ 16*exp L*h) (he : v = s * exp ((x+z)/2)) :
    (s-v)^2 ≤ h * (32 * phi z + 40 * exp L * x) := by
  have he' := one_le_exp hl
  rcases le_total x 1 with hx'|hx'
  · let u := s * exp (x/2)
    have hs' : s = u * exp (-(x/2)) := by
      unfold u
      rw [exp_neg,mul_inv_cancel_right₀ (exp_pos _).ne']
    have hv' : v = u * exp (z/2) := by
      rw [he,add_div,exp_add,mul_assoc]
    have hu : u^2 ≤ 16*h := by
      have ht : 1/2 ≤ exp (-(x/2)) := by linarith only [hx',add_one_le_exp (-(x/2))]
      have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 2) (sq_nonneg u)
      rw [hs',mul_pow] at hs
      linarith only [hh',hs]
    have h₁ : (exp (-(x/2)) - 1)^2 ≤ x := by
      have hnn := exp_pos (-(x/2))
      have hle := exp_le_one_iff.mpr (by linarith only [hx] : -(x/2) ≤ 0)
      nlinarith only [hx,hnn,hle,add_one_le_exp (-(x/2))]
    have h₂ : (exp (z/2) - 1)^2 ≤ phi z := by
      unfold phi
      linarith only [square_exp z,add_one_le_exp (z/2)]
    have h₃ : (exp (-(x/2)) - exp (z/2))^2 ≤ 2 * (x + phi z) := by
      linarith only [h₁,h₂,sq_nonneg (exp (-(x/2)) + exp (z/2) - 2)]
    rw [hs',hv',← mul_sub,mul_pow]
    refine (mul_le_mul hu h₃ (sq_nonneg _) (by positivity)).trans ?_
    have ht := mul_le_mul_of_nonneg_right he' (mul_nonneg hh hx)
    linarith only [ht,mul_nonneg hh hx]
  have hm : h ≤ exp L * h := le_mul_of_one_le_left hh he'
  have hx'' : exp L * h ≤ exp L * h * x := le_mul_of_one_le_right (by positivity) hx'
  linarith only [sq_nonneg (s+v),hs,hv,hm,hx'',mul_nonneg hh (phi_nn z)]

lemma amplitude_bound {p h Y Z L : ℝ} (hp : 0 ≤ p) (hh : 0 < h) (hle : p ≤ 4*h)
    (hy : Y ≤ -log h) (hz : exp (-L/2) ≤ Z) :
    (p * (exp (Y/2) / Z))^2 ≤ 16 * exp L * h := by
  have hz' := (exp_pos _).trans_le hz
  have h₁ : exp Y ≤ h⁻¹ := (exp_le_exp.mpr hy).trans_eq (by rw [exp_neg,exp_log hh])
  have h₂ : (Z^2)⁻¹ ≤ exp L := by
    have he := pow_le_pow_left₀ (exp_pos _).le hz 2
    rw [square_exp,exp_neg] at he
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr he |>.trans_eq (inv_inv _)
  rw [mul_pow,div_pow,square_exp,div_eq_mul_inv]
  refine (mul_le_mul (pow_le_pow_left₀ hp hle 2)
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

end LogRank.BalanceWalk
