module

public import LogRank.ScaleAlgebra.TestInputs

/-!
# Converting squared cut bounds into crossing ratios
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

private lemma cost_sqrt {x X a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (h : a^2 * b^2 * x ≤ X) : √x ≤ √X / (a * b) := by
  rw [le_div_iff₀ (mul_pos ha hb)]
  apply real_square_of_square_le (sqrt_nonneg _)
  have hX := (show 0 ≤ a^2 * b^2 * x by positivity).trans h
  rw [sq_sqrt hX,mul_pow,mul_pow,sq_sqrt hx,mul_comm x]
  exact h

private lemma cost_factors (n s t : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : z^2 ≤ 2 * threshold n s t * x * y) :
    |z| ≤ amplification n / (blockWeight n s * blockWeight n t) * √x * √y := by
  have hs := blockWeight_pos n s
  have ht := blockWeight_pos n t
  have ha := amplification_pos n
  apply real_square_of_square_le (by positivity)
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt hx,sq_sqrt hy]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (threshold_bound _ _ _) hx) hy)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma charge (n : ℕ) (S : Finset A) (T : Finset B) (p : Blocks A) (q : Blocks B)
    {x y X Y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : coeff n (sliced S p)^2 * coeff n (sliced T q)^2 * x ≤ X)
    (hr : coeff n (sliced Sᶜ p)^2 * coeff n (sliced Tᶜ q)^2 * y ≤ Y)
    (h : z^2 ≤ 2 * threshold n (covered p).card (covered q).card * x * y) :
    |(coeff n p^2 * coeff n q^2) * z| ≤
      amplification n * (ratio n S p * ratio n T q) * √X * √Y := by
  have hs := blockWeight_pos n (covered p).card
  have ht := blockWeight_pos n (covered q).card
  have ha := amplification_pos n
  have h1 := coeff_pos n (sliced S p)
  have h2 := coeff_pos n (sliced T q)
  have h3 := coeff_pos n (sliced Sᶜ p)
  have h4 := coeff_pos n (sliced Tᶜ q)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ coeff n p^2 * coeff n q^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left (cost_factors _ _ _ hx hy h) (by positivity)).trans ?_
  have hu := cost_sqrt hx h1 h2 hl
  have hv := cost_sqrt hy h3 h4 hr
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hv
      (sqrt_nonneg _) (by positivity)) (by positivity))
  rw [ratio,ratio]
  exact le_of_eq (by field_simp)

end LogRank.ScaleAlgebra
