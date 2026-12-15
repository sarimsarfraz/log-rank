module
public import LogRank.DyadicGram.Convolution

/-!
# Log-convexity of the squared norms
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Gram
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

open Moments
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma adjacent (hb : ∀ x : G, x+x=0) (v f : G → ℝ) (n : ℕ) :
    sq (atTime v f (n+1))^2 ≤ sq (atTime v f n) * sq (atTime v f (n+2)) := by
  have h : sq (atTime v f (n+1)) =
      ∑ x, atTime v f n x * atTime v f (n+2) x := by
    unfold sq
    simp only [pow_two]
    rw [at_succ v f (n+1),at_succ v f n,step_symm hb]
  rw [h]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma slope (hb : ∀ x : G, x+x=0) (v f : G → ℝ) (n : ℕ) :
    sq (step v f) * sq (atTime v f n) ≤ sq f * sq (atTime v f (n+1)) := by
  induction n with
  | zero => rw [at_succ,at_zero,mul_comm]
  | succ n ih =>
    rcases (sq_nn (atTime v f (n+1))).eq_or_lt with h|h
    · rw [← h,mul_zero]
      exact mul_nonneg (sq_nn _) (sq_nn _)
    apply le_of_mul_le_mul_right _ h
    rw [mul_assoc,← pow_two,mul_assoc]
    have ht := mul_le_mul_of_nonneg_left (adjacent hb v f n) (sq_nn (step v f))
    refine ht.trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (sq_nn _)).trans_eq (by ring)

lemma propagated (hb : ∀ x : G, x+x=0) (v f : G → ℝ) (n : ℕ) :
    sq (step v f) ^ n * sq f ≤ sq f ^ n * sq (atTime v f n) := by
  induction n with
  | zero => simp [at_zero]
  | succ n ih =>
    rw [pow_succ',pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (sq_nn (step v f))).trans ?_
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (slope hb v f _) (pow_nonneg (sq_nn _) _)

lemma sparse_power (hb : ∀ x : G, x+x=0) (v f : G → ℝ)
    (S : Finset G) (hf : ∀ x, f x ≠ 0 → x ∈ S) {n : ℕ} (hn : 1 ≤ n) :
    sq (step v f) ^ n ≤ sq f ^ n * (S.card * power v (2*n) 0) := by
  rcases (sq_nn f).eq_or_lt with h|h
  · have hz (a : G) : f a = 0 := by
      have h₁ : f a^2 ≤ sq f := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ a)
      nlinarith only [h,h₁,sq_nonneg (f a)]
    have hs : step v f = f := by ext; simp [step,hz]
    rw [hs,← h]
    simp only [zero_pow (by omega : n ≠ 0),zero_mul,le_refl]
  apply le_of_mul_le_mul_right _ h
  exact (propagated hb v f n).trans
    ((mul_le_mul_of_nonneg_left (terminal hb v f S hf n)
      (pow_nonneg h.le _)).trans_eq (by ring))

end LogRank.Dyadic.Gram
