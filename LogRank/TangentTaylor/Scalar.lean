module
public import LogRank.TangentArity.Expand

/-!
# Scalar bound for the partial Taylor expansion
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut.Taylor
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open ScaleTransfer.Coord Entropy.Law Prune Transport
open scoped Classical Matrix Kronecker ComplexOrder

variable {S Z a b : ℝ}

/-- Splitting one further slot costs at most the Euclidean norm of the
two possible bounds. Only the first two orders have an additive error. -/
def bonus (t n : ℕ) : ℝ :=
  if t = 0 then 11 * √((n:ℝ)+1) else if t = 1 then 11 else 0

def bound (S Z : ℝ) (r t n : ℕ) :=
  principal S Z t r * (1 / S^2 + 1)^n + bonus t n

lemma bonus_nn (t n : ℕ) : 0 ≤ bonus t n := by
  unfold bonus
  split_ifs <;> positivity

lemma bonus_zero (t : ℕ) : bonus t 0 = extra t := by
  unfold bonus extra
  split_ifs <;> simp <;> omega

lemma bonus_succ (hab : a^2+b^2 ≤ 1) (t n : ℕ) :
    a * bonus t n + b * bonus (t+1) n ≤ bonus t (n+1) := by
  have ha : a ≤ 1 := by nlinarith only [hab, sq_nonneg b]
  by_cases h : t = 0
  · subst t
    simp only [bonus, ↓reduceIte, zero_add, one_ne_zero, Nat.cast_add, Nat.cast_one]
    let u := √((n:ℝ)+1)
    have hu : u^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
    have hsq : (a*u+b)^2 ≤ (n:ℝ)+1+1 := by
      calc
        (a*u+b)^2 ≤ (a^2+b^2)*(u^2+1) := by nlinarith only [sq_nonneg (a-b*u)]
        _ ≤ 1*(u^2+1) := mul_le_mul_of_nonneg_right hab (by positivity)
        _ = _ := by rw [hu, one_mul]
    have hh := Real.le_sqrt_of_sq_le hsq
    unfold u at hh
    linarith only [hh]
  · have he : t + 1 ≠ 1 := by omega
    simp only [bonus, h, he, Nat.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]
    split <;> linarith only [ha]

lemma bound_zero (S Z : ℝ) (r t : ℕ) :
    bound S Z r t 0 = principal S Z t r + extra t := by
  simp [bound, bonus_zero]

lemma bound_cut (hS : 1 ≤ S) (hZ : 1 ≤ Z) (r t n : ℕ) :
    Z / S^(2*t) ≤ bound S Z r t n := by
  have hs : 0 < S := by linarith
  have hz : 0 < Z := by linarith
  unfold bound principal
  refine le_add_of_le_of_nonneg ?_ (bonus_nn _ _)
  refine le_mul_of_one_le_right ?_ (one_le_pow₀ (le_add_of_nonneg_left (by positivity))) |>.trans' ?_
  · positivity
  · exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hz.le
      (one_le_pow₀ (one_le_pow₀ hS))) (by positivity)

lemma bound_succ (hS : 1 ≤ S) (hZ : 1 ≤ Z) (hab : a^2+b^2 ≤ 1) (r t n : ℕ) :
    a * bound S Z r t n + b * bound S Z r (t+1) n ≤ bound S Z r t (n+1) := by
  have hs : 0 < S := by linarith
  have hz : 0 < Z := by linarith
  have ha : a ≤ 1 := by nlinarith only [hab, sq_nonneg b]
  have hb : b ≤ 1 := by nlinarith only [hab, sq_nonneg a]
  let u := (1 / S^2 + 1)^n
  have hp (t) : 0 ≤ principal S Z t r * u := by unfold principal u; positivity
  have he : principal S Z t r * (1 / S^2 + 1)^(n+1) =
      principal S Z t r * u + principal S Z (t+1) r * u := by
    unfold principal u
    rw [pow_succ, Nat.mul_add, Nat.mul_one, pow_add S]
    ring
  unfold bound
  rw [he, mul_add a, mul_add b, add_add_add_comm]
  exact add_le_add (add_le_add (mul_le_of_le_one_left (hp _) ha)
    (mul_le_of_le_one_left (hp _) hb)) (bonus_succ hab t n)

lemma bound_final (hS : 1000 ≤ S) (hZ : 1 ≤ Z) (r n : ℕ) (hn : (n:ℝ) ≤ S) :
    bound S Z r 0 n ≤ 10^4*√S*Z^2*(S^1000)^r := by
  have hs : 1 ≤ S := by linarith
  have hs' : 0 < S := by linarith
  have hz : 0 < Z := by linarith
  have hu : 1 ≤ (S^1000)^r := one_le_pow₀ (one_le_pow₀ hs)
  have hv : 1 ≤ √S := Real.one_le_sqrt.mpr hs
  have hdeg : (1 / S^2 + 1)^n ≤ 2 := by
    apply degree_sum (by positivity)
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    nlinarith only [hn,hS]
  have hsmall : √((n:ℝ)+1) ≤ 2 * √S := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hs'.le]
    linarith
  have h₁ : Z * (S^1000)^r ≤ √S * Z^2 * (S^1000)^r :=
    mul_le_mul_of_nonneg_right ((show Z ≤ Z^2 by nlinarith only [hZ]).trans
      (le_mul_of_one_le_left (sq_nonneg Z) hv)) (by positivity)
  have h₂ : √S ≤ √S * Z^2 * (S^1000)^r :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg S) (one_le_pow₀ hZ)).trans
      (le_mul_of_one_le_right (by positivity) hu)
  simp only [bound, principal, Nat.mul_zero, pow_zero, div_one, bonus, ↓reduceIte]
  linarith only [h₁, h₂, hsmall, mul_le_mul_of_nonneg_left hdeg
    (show 0 ≤ Z * (S^1000)^r by positivity), Real.sqrt_nonneg S]

end LogRank.TangentArity.Cut.Taylor
