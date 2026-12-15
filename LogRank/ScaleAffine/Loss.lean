module

public import LogRank.ScaleAffine.Interface

/-!
# Budgeting affine word errors by the number of high positions
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

open Function

variable {B b δ ε ω E : ℝ} {m n : ℕ}

def size (m : ℕ) (B : ℝ) := 10*((m:ℝ)+1)*(B+1)

def budget (m : ℕ) (B δ ε ω : ℝ) (n : ℕ) :=
  size m B ^ (4*n+m) * (δ+ε+ω)

lemma size_bounds (m : ℕ) (hB : 1 ≤ B) :
    10 ≤ size m B ∧ B ≤ size m B ∧ (m:ℝ) ≤ size m B := by
  unfold size
  have h : 0 ≤ (m:ℝ) * B := mul_nonneg (by positivity) (zero_le_one.trans hB)
  have h' : 0 ≤ (m:ℝ) := by positivity
  constructor
  · linarith
  constructor <;> linarith

lemma size_ge (m : ℕ) (hB : 1 ≤ B) : 1 ≤ size m B :=
  (show (1:ℝ) ≤ 10 by norm_num).trans (size_bounds m hB).1

lemma budget_base (m n : ℕ) (hB : 1 ≤ B) (hd : 0 ≤ δ) (he : 0 ≤ ε) (hw : 0 ≤ ω) :
    δ+ε+ω ≤ budget m B δ ε ω n :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (size_ge m hB))

lemma budget_term (m n : ℕ) (hB : 1 ≤ B) (hd : 0 ≤ δ) (he : 0 ≤ ε) (hw : 0 ≤ ω) :
    ω*B^m ≤ budget m B δ ε ω n := by
  rw [mul_comm]
  refine mul_le_mul ?_ (le_add_of_nonneg_left (add_nonneg hd he)) hw
    (pow_nonneg (zero_le_one.trans (size_ge m hB)) _)
  exact (pow_le_pow_left₀ (zero_le_one.trans hB) (size_bounds m hB).2.1 _).trans
    (pow_le_pow_right₀ (size_ge m hB) (by omega))

lemma budget_next (m n : ℕ) (B δ ε ω : ℝ) :
    budget m B δ ε ω (n+1) = (size m B)^4 * budget m B δ ε ω n := by
  rw [budget,budget,show 4*(n+1)+m = 4+(4*n+m) by omega,pow_add,mul_assoc]

lemma budget_total (m : ℕ) (hB : 1 ≤ B) (hd : 0 ≤ δ) (he : 0 ≤ ε) (hw : 0 ≤ ω) :
    budget m B δ ε ω m ≤ wordLoss m B * (δ+ε+ω) := by
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact pow_le_pow_right₀ (size_ge m hB) (show 4*m+m ≤ 10*(m+1) by omega)

lemma size_step (m : ℕ) (hB : 1 ≤ B) (hb : 1 ≤ b) (hb' : b ≤ B) :
    2 + b^2*m*7 ≤ size m B ^ 4 := by
  obtain ⟨h₁,h₂,h₃⟩ := size_bounds m hB
  have hs := size_ge m hB
  have hp := mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hb) (hb'.trans h₂) 2)
    h₃ (by positivity) (sq_nonneg _)
  have hq : 1 ≤ size m B ^ 3 := one_le_pow₀ hs
  have hr := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hq)
  linarith only [hp,hq,hr]

lemma accumulate {a a' c c' s s' : ℝ} (hB : 1 ≤ B) (hb : 1 ≤ b) (hb' : b ≤ B)
    (hE : 0 ≤ E) (he : ε ≤ E) (h : |a - (c + b^2*s)| ≤ ε)
    (h' : a' - c' = b^2*s') (hc : |c-c'| ≤ E) (hs : |s-s'| ≤ m*(7*E)) :
    |a-a'| ≤ size m B ^ 4 * E := by
  have heq : a-a' = a - (c + b^2*s) + (c-c') + b^2*(s-s') := by
    linarith only [h']
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
  have hx := (abs_add_le _ _).trans (add_le_add h hc)
  linarith only [hx,he,mul_le_mul_of_nonneg_left hs (sq_nonneg b),
    mul_le_mul_of_nonneg_right (size_step m hB hb hb') hE]

end LogRank.ScaleAffine
