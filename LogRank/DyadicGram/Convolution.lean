module
public import LogRank.DyadicMoments.Power

/-!
# A sparse input estimate from one even convolution return
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Gram
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

open Moments

variable {G : Type} [Fintype G] [AddCommGroup G]

def sq (f : G → ℝ) := ∑ x, f x ^ 2

def step (v f : G → ℝ) (x : G) := ∑ t, v t * f (x-t)

omit [AddCommGroup G] in
lemma sq_nn (f : G → ℝ) : 0 ≤ sq f := sum_nonneg fun _ _ => sq_nonneg _

lemma step_symm (hb : ∀ x : G, x+x=0) (v f g : G → ℝ) :
    (∑ x, step v f x * g x) = ∑ x, f x * step v g x := by
  simp only [step,sum_mul,mul_sum]
  rw [sum_comm,sum_comm (f := fun x t => f x * (v t * g (x-t)))]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_shift t (fun x => v t * f (x-t) * g x)]
  refine sum_congr rfl fun x _ => ?_
  have h : t+x = x-t := by rw [sub_eq_add_neg,show -t=t by exact neg_eq_iff_add_eq_zero.mpr (hb _),add_comm]
  rw [add_sub_cancel_left,h]
  ring

/-- Convolve the input with an arbitrary ordered convolution power. -/
def atTime (v f : G → ℝ) (n : ℕ) (x : G) :=
  ∑ a, f a * power v n (x-a)

lemma at_zero (v f : G → ℝ) : atTime v f 0 = f := by
  ext x
  simp [atTime,power_zero,sub_eq_zero]

lemma at_succ (v f : G → ℝ) (n : ℕ) :
    atTime v f (n+1) = step v (atTime v f n) := by
  ext x
  simp only [atTime,step,power_succ,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => ?_
  rw [sub_right_comm x a t,mul_left_comm]

lemma reflect (hb : ∀ x : G, x+x=0) (v f g : G → ℝ) (m n : ℕ) :
    (∑ x, atTime v f m x * atTime v g n x) = ∑ x, f x * atTime v g (n+m) x := by
  induction m generalizing n with
  | zero => rw [at_zero,add_zero]
  | succ m ih =>
    rw [at_succ,step_symm hb,← at_succ,ih]
    rw [show n+1+m=n+(m+1) by omega]

lemma return_identity (hb : ∀ x : G, x+x=0) (v : G → ℝ) (n : ℕ) :
    sq (power v n) = power v (2*n) 0 := by
  let f : G → ℝ := fun x => if x = 0 then 1 else 0
  have he (m : ℕ) : atTime v f m = power v m := by
    ext x
    simp [atTime,f]
  have h := reflect hb v f f n n
  simp only [he,← two_mul] at h
  simpa [f,sq,pow_two] using h

lemma terminal (hb : ∀ x : G, x+x=0) (v f : G → ℝ)
    (S : Finset G) (hf : ∀ x, f x ≠ 0 → x ∈ S) (n : ℕ) :
    sq (atTime v f n) ≤ S.card * sq f * power v (2*n) 0 := by
  have hm (x : G) : atTime v f n x = ∑ a ∈ S, f a * power v n (x-a) := by
    refine (sum_subset (subset_univ S) fun a _ ha => ?_).symm
    rw [not_ne_iff.mp (mt (hf a) ha),zero_mul]
  have hn : (∑ a ∈ S, f a^2) ≤ sq f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hx (x : G) : atTime v f n x ^ 2 ≤ sq f * (∑ a ∈ S, power v n (x-a)^2) := by
    rw [hm]
    exact (sum_mul_sq_le_sq_mul_sq S f _).trans
      (mul_le_mul_of_nonneg_right hn (sum_nonneg fun _ _ => sq_nonneg _))
  have hr (a : G) : ∑ x, power v n (x-a)^2 = power v (2*n) 0 := by
    rw [← sum_shift a (fun x => power v n (x-a)^2)]
    simp only [add_sub_cancel_left]
    exact return_identity hb v n
  refine (sum_le_sum (s := univ) fun x _ => hx x).trans_eq ?_
  rw [← mul_sum,sum_comm]
  simp only [hr,sum_const,nsmul_eq_mul]
  ring

end LogRank.Dyadic.Gram
