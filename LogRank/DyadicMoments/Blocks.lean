module
public import LogRank.DyadicMoments.Power

/-! One nonzero position in every block of a weighted word. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Moments
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park.Many

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {v : G → ℝ} (hv : ∀ a, 0 ≤ v a) (h₀ : v 0 = 1)
include hv h₀

lemma power_mono (h : G) : Monotone (fun n => power v n h) := by
  apply monotone_nat_of_le_succ
  intro n
  change power v n h ≤ power v (n+1) h
  rw [weight_split _ h₀]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ =>
    mul_nonneg (cut_nn _ hv _) (power_nn _ hv _ _))

lemma block (n b : ℕ) (h : G) :
    b * (∑ a, cut v a * power v n (h-a)) ≤ power v (n+b) h := by
  induction b with
  | zero => rw [Nat.cast_zero,zero_mul]; exact power_nn v hv _ _
  | succ b ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc,weight_split _ h₀]
    refine add_le_add ih (sum_le_sum (fun a _ => ?_))
    exact mul_le_mul_of_nonneg_left (power_mono hv h₀ (h-a) (Nat.le_add_right _ _))
      (cut_nn v hv a)

/-- Each of m blocks has b disjoint choices for its unique nonzero letter. -/
theorem blocks (m b : ℕ) (h : G) :
    (b:ℝ)^m * power (cut v) m h ≤ power v (m*b) h := by
  induction m generalizing h with
  | zero => rw [pow_zero,one_mul,zero_mul,power_zero,power_zero]
  | succ m ih =>
    rw [Nat.succ_mul,power_succ,pow_succ',mul_assoc]
    refine le_trans ?_ (block hv h₀ _ _ _)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih _) (cut_nn v hv _)

end LogRank.Dyadic.Moments
