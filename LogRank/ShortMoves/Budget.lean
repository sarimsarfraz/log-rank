module
public import LogRank.ShortMoves.Clean

/-! Numerical bounds for the alphabet tests and the final communication cost. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Real

variable {R m d : ℕ} {G : ℝ}

def ell (R : ℕ) := 1 + log (2*(R:ℝ))

lemma ell_one (hr : 1 ≤ R) : 1 ≤ ell R := by
  have h : 1 ≤ (R:ℝ) := Nat.one_le_cast.mpr hr
  exact le_add_of_nonneg_right (log_nonneg (by linarith : 1 ≤ 2*(R:ℝ)))

lemma plus_log (hr : 1 ≤ R) : log ((R:ℝ)+1) ≤ log (2*(R:ℝ)) := by
  have h : 1 ≤ (R:ℝ) := Nat.one_le_cast.mpr hr
  exact log_le_log (by positivity) (by linarith)

lemma gap_upper (hr : 1 ≤ R) (m : ℕ) : gap R m ≤ 12*(1+(m:ℝ))*ell R := by
  have h₁ := ell_one hr
  have h₂ := plus_log hr
  have h₃ := log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)
  have h₄ := log_le_sub_one_of_pos (show (0:ℝ)<m+1 by positivity)
  unfold gap penalty
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity)]
  unfold ell at *
  nlinarith [Nat.cast_nonneg (α:=ℝ) m]

lemma level_log (hr : 1 ≤ R) (m : ℕ) :
    1 + log (2*(((R+1)^m:ℕ):ℝ)) ≤ 2*(1+(m:ℝ))*ell R := by
  have h₁ := ell_one hr
  have h₂ := plus_log hr
  have h₃ := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  push_cast
  rw [log_mul (by norm_num) (by positivity),log_pow]
  unfold ell at *
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (show 0 ≤ 1+log (2*(R:ℝ)) by linarith)]

lemma poly_one {x y g : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hg : 1 ≤ g) :
    1 ≤ x^2*g*y :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) hg) hy

lemma cost_upper (hr : 1 ≤ R) (hg : 1 ≤ G) (m : ℕ) :
    cost R m G + 1 ≤ 300*(1+(m:ℝ))^2*G*ell R := by
  have h₁ := ell_one hr
  have h₂ := gap_upper hr m
  have h₃ := gap_pos R m
  have h₄ := poly_one (by simp : 1 ≤ 1+(m:ℝ)) h₁ hg
  have hh : 18*m*gap R m*G ≤ 216*(1+(m:ℝ))^2*G*ell R := calc
    _ ≤ 18*(1+(m:ℝ))*(12*(1+(m:ℝ))*ell R)*G := by
      have : 0 ≤ ell R := by linarith
      have : 0 ≤ G := by linarith
      gcongr
      linarith
    _ = _ := by ring
  unfold cost
  linarith only [h₄,hh]

lemma input_budget (hr : 1 ≤ R) (hg : 1 ≤ G) (m : ℕ) :
    (m:ℝ) * peelBudget (cost R m G+1) ((R+1)^m) ≤
      10^8 * (1+(m:ℝ))^5 * G * ell R^2 := by
  have he := ell_one hr
  have he' : 0 ≤ ell R := by linarith
  have hg' : 0 ≤ G := by linarith
  have hc := cost_upper hr hg m
  have hl := level_log hr m
  have h₁ : 1 + (cost R m G+1) + log (2*(((R+1)^m:ℕ):ℝ)) ≤
      302*(1+(m:ℝ))^2*G*ell R := by
    have hx : (1+(m:ℝ))*ell R ≤ (1+(m:ℝ))^2*G*ell R := by
      refine mul_le_mul_of_nonneg_right ?_ he'
      exact le_trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) m] : 1+(m:ℝ) ≤ (1+(m:ℝ))^2)
        (le_mul_of_one_le_right (by positivity) hg)
    linarith only [hc,hl,hx]
  have h₂ : 1 ≤ (R+1)^m := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h₃ : 0 ≤ cost R m G + 1 := by linarith [cost_pos R m hg']
  have h₄ := peel_bound h₃ h₂
  have h₅ := ell_one h₂
  unfold ell at h₅
  have h₆ : (peelBudget (cost R m G+1) ((R+1)^m):ℝ) ≤
      200*(302*(1+(m:ℝ))^2*G*ell R) * (2*(1+(m:ℝ))*ell R) :=
    h₄.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hl
      (by linarith) (by positivity))
  calc
    _ ≤ (1+(m:ℝ)) * (200*(302*(1+(m:ℝ))^2*G*ell R) * (2*(1+(m:ℝ))*ell R)) :=
      mul_le_mul (by linarith) h₆ (by positivity) (by positivity)
    _ = 120800*(1+(m:ℝ))^4*G*ell R^2 := by ring
    _ ≤ _ := by gcongr <;> norm_num

lemma final_budget {a b l : ℝ} (hr : 1 ≤ R) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hd : (d : ℝ) ≤ 10^8 * (1+(5:ℝ))^5 * (1+4*l*a*b) * ell R^2) :
    (peelBudget ((1+3*d:ℕ):ℝ) R : ℝ) ≤
      10^20 * (1+l*a*b)*ell R^3 := by
  have h₀ := peel_bound (A := ((1+3*d:ℕ):ℝ)) (by positivity) hr
  have he := ell_one hr
  have hp : 0 ≤ l*a*b := by positivity
  have h₁ : ell R ≤ (1+l*a*b)*ell R^2 := by
    exact (by nlinarith : ell R ≤ ell R^2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  have h₂ := mul_le_mul_of_nonneg_right (show 1+4*l*a*b ≤ 4*(1+l*a*b) by linarith)
    (sq_nonneg (ell R))
  change _ ≤ 200 * _ * ell R at h₀
  refine h₀.trans ?_
  rw [pow_succ _ 2,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ ell R)
  push_cast
  linarith only [hd,h₁,h₂,he,show ell R = 1 + log (2*(R:ℝ)) from rfl]

end LogRank.ShortMoves
