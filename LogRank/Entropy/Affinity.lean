module

public import LogRank.Entropy.Mix

/-!
# Hellinger affinity against an arbitrary forecast

The square roots of sufficiently separated translates are almost
orthogonal. A thresholded sum of squared correlations has a constant
bound. Raising the correlations to a power controls the remaining tail.
-/

@[expose] public section
noncomputable section

namespace LogRank.Entropy.Law

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] [AddCommGroup A] (w : Law A)

/-- Affinity of a translated law with a nonnegative weight q. -/
def corr (q : A → ℝ) (x : A) : ℝ := ∑ z, √(w (z-x)) * √(q z)

theorem corr_nn (q : A → ℝ) (x : A) : 0 ≤ w.corr q x :=
  sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem corr_shift (q : A → ℝ) (x : A) :
    w.corr q x = ∑ s, √(w s) * √(q (x+s)) := by
  rw [corr,← sum_shift x (fun z => √(w (z-x)) * √(q z))]
  simp only [add_sub_cancel_left]

theorem corr_pos (q : A → ℝ) (x : A) (h : ∀ s, 0 < w s → 0 < q (x+s)) :
    0 < w.corr q x := by
  obtain ⟨s,hs⟩ := w.exists_pos
  rw [corr_shift]
  exact (mul_pos (sqrt_pos.mpr hs) (sqrt_pos.mpr (h s hs))).trans_le
    (single_le_sum (f := fun t => √(w t) * √(q (x+t)))
      (fun t _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (mem_univ s))

theorem corr_kl (q : A → ℝ) (x : A) (h : ∀ s, 0 < w s → 0 < q (x+s)) :
    -2 * log (w.corr q x) ≤ w.E (fun s => log (w s) - log (q (x+s))) := by
  have hl := w.log_sum (fun s => √(w s) * √(q (x+s)))
    (fun s => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    (fun s hs => mul_pos (sqrt_pos.mpr hs) (sqrt_pos.mpr (h s hs)))
  have he := w.E_congr (f := fun s => log (√(w s) * √(q (x+s))) - log (w s))
    (g := fun s => (-1/2) * (log (w s) - log (q (x+s))))
    (fun s hs => by
      rw [log_mul (sqrt_pos.mpr hs).ne' (sqrt_pos.mpr (h s hs)).ne',
          log_sqrt hs.le,log_sqrt (h s hs).le]
      ring)
  rw [he,E_mul_left,← corr_shift] at hl
  linarith

theorem corr_sq_le_one {q : A → ℝ} (hq : ∀ z, 0 ≤ q z)
    (ht : ∑ z, q z ≤ 1) (x : A) : w.corr q x ^ 2 ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun z => √(w (z-x))) (fun z => √(q z))
  simp only [sq_sqrt (w.nn _),sq_sqrt (hq _),sum_unshift,w.total,one_mul] at h
  exact h.trans ht

@[simp] theorem affinity_zero : w.affinity 0 = 1 := by
  simp only [affinity,sub_zero,Real.mul_self_sqrt (w.nn _),w.total]

theorem bessel {q : A → ℝ} (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z ≤ 1)
    (T : Finset A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → w.affinity (y-x) ≤ δ) :
    (∑ x ∈ T, w.corr q x ^ 2)^2 ≤
      (∑ x ∈ T, w.corr q x ^ 2) + δ * (∑ x ∈ T, w.corr q x)^2 := by
  let c := w.corr q
  let v := fun z => ∑ x ∈ T, c x * √(w (z-x))
  have e₁ : ∑ z, v z * √(q z) = ∑ x ∈ T, c x ^ 2 := by
    simp only [v,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc,← mul_sum,sq]
    rfl
  have e₂ : ∑ z, v z ^ 2 = ∑ x ∈ T, ∑ y ∈ T, c x * c y * w.affinity (y-x) := by
    simp only [v,sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [affinity_sub,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h₁ := sum_mul_sq_le_sq_mul_sq univ v (fun z => √(q z))
  simp only [e₁,sq_sqrt (hq _)] at h₁
  refine h₁.trans ?_
  calc
    _ ≤ ∑ z, v z ^ 2 := mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) ht
    _ = _ := e₂
    _ ≤ ∑ x ∈ T, (c x ^ 2 + δ * (c x * ∑ y ∈ T, c y)) := by
      refine sum_le_sum fun x hx => ?_
      calc
        _ ≤ ∑ y ∈ T, ((if y = x then c x ^ 2 else 0) + δ * (c x * c y)) := by
          refine sum_le_sum fun y hy => ?_
          by_cases he : y = x
          · subst y
            rw [ite_eq_left rfl,sub_self,affinity_zero,mul_one,sq]
            exact le_add_of_nonneg_right (mul_nonneg hδ (mul_self_nonneg _))
          rw [ite_eq_right he,zero_add,mul_comm δ]
          exact mul_le_mul_of_nonneg_left (hsep x hx y hy (Ne.symm he))
            (mul_nonneg (w.corr_nn q x) (w.corr_nn q y))
        _ = _ := by simp [sum_add_distrib,← mul_sum,hx]
    _ = _ := by rw [sum_add_distrib,← mul_sum,← sum_mul,sq (∑ _ ∈ _, _)]

theorem heavy_corr {q : A → ℝ} (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z ≤ 1)
    (T : Finset A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → w.affinity (y-x) ≤ δ)
    (hheavy : ∀ x ∈ T, 2 * δ ≤ w.corr q x ^ 2) :
    ∑ x ∈ T, w.corr q x ^ 2 ≤ 2 := by
  let s := ∑ x ∈ T, w.corr q x ^ 2
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have hcard : (T.card : ℝ) * (2 * δ) ≤ s := by
    simpa using (sum_le_sum hheavy)
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (w.corr q)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have hB := w.bessel hq ht T hδ hsep
  have h₁ : s ^ 2 ≤ s + s ^ 2 / 2 := by
    linarith [mul_le_mul_of_nonneg_left hcs hδ,mul_le_mul_of_nonneg_right hcard hs]
  change s ≤ 2
  nlinarith

/-- A summable coding weight obtained without ordering the labels. -/
theorem corr_power {q : A → ℝ} (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z ≤ 1)
    (F : Finset A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → w.affinity (y-x) ≤ δ)
    {d : ℕ} (hd : 1 ≤ d) :
    (∑ x ∈ F, (w.corr q x ^ 2 / 2)^d) ≤ 2 + F.card * δ^d := by
  let T := F.filter (fun x => 2 * δ ≤ w.corr q x ^ 2)
  have hT : T ⊆ F := filter_subset _ _
  have hheavy : ∑ x ∈ T, w.corr q x ^ 2 ≤ 2 := w.heavy_corr hq ht T hδ
    (fun x hx y hy => hsep x (hT hx) y (hT hy)) (fun _ hx => (mem_filter.mp hx).2)
  calc
    _ ≤ ∑ x ∈ F, ((if x ∈ T then w.corr q x ^ 2 else 0) + δ^d) := by
      refine sum_le_sum fun x hx => ?_
      have hnn : 0 ≤ w.corr q x ^ 2 / 2 := by positivity
      by_cases he : x ∈ T
      · rw [ite_eq_left he]
        have hle : w.corr q x ^ 2 / 2 ≤ 1 := by linarith [w.corr_sq_le_one hq ht x]
        refine le_trans (pow_le_pow_of_le_one hnn hle hd) ?_
        rw [pow_one]
        linarith [pow_nonneg hδ d]
      rw [ite_eq_right he,zero_add]
      have hl : w.corr q x ^ 2 < 2 * δ := lt_of_not_ge fun h => he (mem_filter.mpr ⟨hx,h⟩)
      exact pow_le_pow_left₀ hnn (by linarith) _
    _ = (∑ x ∈ T, w.corr q x ^ 2) + F.card * δ^d := by
      rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr hT,sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add_left hheavy _

end LogRank.Entropy.Law
