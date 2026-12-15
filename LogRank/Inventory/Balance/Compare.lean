module

public import LogRank.Inventory.Balance.Exceptions

/-!
# Comparing coefficients on one sum fiber

The summands of the old polynomial square are real multiples of
the summands of the rescaled square. Those multipliers are bounded
by one common value, and equal it off the exceptional set.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Balance

variable {A : Type} {s : Finset A} {u v : A → ℂ} {r : A → ℝ} {G : A → Prop} {L N Z : ℝ}

private lemma sum_sq (s : Finset A) (f : A → ℂ) :
    ‖∑ a ∈ s, f a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun a => ‖f a‖)

private lemma gap (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ L)
    (hv : ∀ i ∈ s, v i = r i • u i) (hg : ∀ i ∈ s, G i → r i = L) :
    ‖L • (∑ i ∈ s, u i) - ∑ i ∈ s, v i‖ ^ 2 ≤
      s.card * (L ^ 2 * ∑ i ∈ s, if G i then 0 else ‖u i‖ ^ 2) := by
  rw [smul_sum, ← sum_sub_distrib, mul_sum]
  refine (sum_sq _ _).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _))
  rw [hv i hi]
  by_cases h : G i
  · simp [h, hg i hi h]
  have hn := sub_nonneg.mpr (hr _ hi).2
  rw [ite_eq_right h, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (sub_le_self L (hr _ hi).1) _)
    (sq_nonneg _)

private lemma estimate_sum (hZ : 0 ≤ Z) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ L)
    (hv : ∀ i ∈ s, v i = r i • u i) (hu : ∀ i ∈ s, ‖u i‖ ≤ Z * r i) :
    ‖∑ i ∈ s, v i‖ ≤ s.card * (Z * L ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, Z * L ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      rw [hv i hi, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr _ hi).1]
      refine (mul_le_mul_of_nonneg_left (hu i hi) (hr _ hi).1).trans ?_
      rw [mul_left_comm, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr _ hi).1 (hr _ hi).2 _) hZ
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma compare_fiber (hZ : 0 ≤ Z) (hL : 0 ≤ L) (hn : (s.card : ℝ) ≤ N)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ L) (hv : ∀ i ∈ s, v i = r i • u i)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ Z * r i) (hg : ∀ i ∈ s, G i → r i = L) :
    ‖∑ i ∈ s, u i‖ ^ 2 ≤ 2 * N *
      (Z * ‖∑ i ∈ s, v i‖ + ∑ i ∈ s, if G i then 0 else ‖u i‖ ^ 2) := by
  have hbad : 0 ≤ ∑ i ∈ s, if G i then 0 else ‖u i‖ ^ 2 :=
    sum_nonneg fun _ _ => by split; exact le_rfl; exact sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
    (by norm_num : (0:ℝ) ≤ 2)) (add_nonneg (mul_nonneg hZ (norm_nonneg _)) hbad))
  rcases hL.eq_or_lt with h|h
  · have hz (i) (hi : i ∈ s) : u i = 0 := by
      have he : r i = 0 := le_antisymm ((hr i hi).2.trans_eq h.symm) (hr i hi).1
      exact norm_le_zero_iff.mp (by simpa [he] using hu i hi)
    rw [sum_eq_zero hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have he := mul_le_mul_of_nonneg_right (estimate_sum hZ hr hv hu)
    (norm_nonneg (∑ i ∈ s, v i))
  have ht := norm_le_norm_sub_add (L • (∑ i ∈ s, u i)) (∑ i ∈ s, v i)
  have hh := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL, mul_pow] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  linarith only [he, hh, gap hr hv hg,
    sq_nonneg (‖L • (∑ i ∈ s, u i) - ∑ i ∈ s, v i‖ - ‖∑ i ∈ s, v i‖)]

end LogRank.Balance
