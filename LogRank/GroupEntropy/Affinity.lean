module

public import LogRank.GroupEntropy.Forecast
public import LogRank.GroupEntropy.Observations

/-!
# Hellinger affinity against an arbitrary forecast

The square roots of sufficiently separated output distributions are almost
orthogonal. A thresholded sum of squared correlations has a constant
bound. Raising the correlations to a power controls the remaining tail.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Entropy Entropy.Law Finset Real
open scoped Classical

variable {A : Type} [Fintype A] (w : Law A)

/-- Affinity of a law with a nonnegative weight q. -/
def corr (q : A → ℝ) : ℝ := ∑ z, √(w z) * √(q z)

theorem corr_nn (q : A → ℝ) : 0 ≤ corr w q :=
  sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem corr_pos (q : A → ℝ) (h : ∀ s, 0 < w s → 0 < q s) :
    0 < corr w q := by
  obtain ⟨s,hs⟩ := w.exists_pos
  exact (mul_pos (sqrt_pos.mpr hs) (sqrt_pos.mpr (h s hs))).trans_le
    (single_le_sum (f := fun t => √(w t) * √(q t))
      (fun t _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (mem_univ s))

theorem corr_kl (q : A → ℝ) (h : ∀ s, 0 < w s → 0 < q s) :
    -2 * log (corr w q) ≤ w.E (fun s => log (w s) - log (q s)) := by
  have hl := w.log_sum (fun s => √(w s) * √(q s))
    (fun s => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    (fun s hs => mul_pos (sqrt_pos.mpr hs) (sqrt_pos.mpr (h s hs)))
  have he := w.E_congr (f := fun s => log (√(w s) * √(q s)) - log (w s))
    (g := fun s => (-1/2) * (log (w s) - log (q s)))
    (fun s hs => by
      rw [log_mul (sqrt_pos.mpr hs).ne' (sqrt_pos.mpr (h s hs)).ne',
          log_sqrt hs.le,log_sqrt (h s hs).le]
      ring)
  rw [he,E_mul_left,← corr] at hl
  linarith

theorem corr_sq_le_one {q : A → ℝ} (hq : ∀ z, 0 ≤ q z)
    (ht : ∑ z, q z ≤ 1) : corr w q ^ 2 ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun z => √(w z)) (fun z => √(q z))
  simp only [sq_sqrt (w.nn _),sq_sqrt (hq _),w.total,one_mul] at h
  exact h.trans ht

def aff (v : Law A) : ℝ := corr w v

@[simp] theorem aff_self : aff w w = 1 := by
  simp only [aff,corr,Real.mul_self_sqrt (w.nn _),w.total]

variable (W : A → Law A)

theorem bessel {q : A → ℝ} (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z ≤ 1)
    (T : Finset A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → aff (W x) (W y) ≤ δ) :
    (∑ x ∈ T, corr (W x) q ^ 2)^2 ≤
      (∑ x ∈ T, corr (W x) q ^ 2) + δ * (∑ x ∈ T, corr (W x) q)^2 := by
  let c := (fun x => corr (W x) q)
  let v := fun z => ∑ x ∈ T, c x * √(W x z)
  have e₁ : ∑ z, v z * √(q z) = ∑ x ∈ T, c x ^ 2 := by
    simp only [v,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc,← mul_sum,sq]
    rfl
  have e₂ : ∑ z, v z ^ 2 = ∑ x ∈ T, ∑ y ∈ T, c x * c y * aff (W x) (W y) := by
    simp only [v,sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [aff,corr,mul_sum]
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
            rw [ite_eq_left rfl,aff_self,mul_one,sq]
            exact le_add_of_nonneg_right (mul_nonneg hδ (mul_self_nonneg _))
          rw [ite_eq_right he,zero_add,mul_comm δ]
          exact mul_le_mul_of_nonneg_left (hsep x hx y hy (Ne.symm he))
            (mul_nonneg (corr_nn (W x) q) (corr_nn (W y) q))
        _ = _ := by simp [sum_add_distrib,← mul_sum,hx]
    _ = _ := by rw [sum_add_distrib,← mul_sum,← sum_mul,sq (∑ _ ∈ _, _)]

theorem heavy_corr {q : A → ℝ} (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z ≤ 1)
    (T : Finset A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → aff (W x) (W y) ≤ δ)
    (hheavy : ∀ x ∈ T, 2 * δ ≤ corr (W x) q ^ 2) :
    ∑ x ∈ T, corr (W x) q ^ 2 ≤ 2 := by
  let s := ∑ x ∈ T, corr (W x) q ^ 2
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have hcard : (T.card : ℝ) * (2 * δ) ≤ s := by
    simpa using (sum_le_sum hheavy)
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) ((fun x => corr (W x) q))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have hB := bessel W hq ht T hδ hsep
  have h₁ : s ^ 2 ≤ s + s ^ 2 / 2 := by
    linarith [mul_le_mul_of_nonneg_left hcs hδ,mul_le_mul_of_nonneg_right hcard hs]
  change s ≤ 2
  nlinarith

/-- A summable coding weight obtained without ordering the labels. -/
theorem corr_power {q : A → ℝ} (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z ≤ 1)
    (F : Finset A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → aff (W x) (W y) ≤ δ)
    {d : ℕ} (hd : 1 ≤ d) :
    (∑ x ∈ F, (corr (W x) q ^ 2 / 2)^d) ≤ 2 + F.card * δ^d := by
  let T := F.filter (fun x => 2 * δ ≤ corr (W x) q ^ 2)
  have hT : T ⊆ F := filter_subset _ _
  have hheavy : ∑ x ∈ T, corr (W x) q ^ 2 ≤ 2 := heavy_corr W hq ht T hδ
    (fun x hx y hy => hsep x (hT hx) y (hT hy)) (fun _ hx => (mem_filter.mp hx).2)
  calc
    _ ≤ ∑ x ∈ F, ((if x ∈ T then corr (W x) q ^ 2 else 0) + δ^d) := by
      refine sum_le_sum fun x hx => ?_
      have hnn : 0 ≤ corr (W x) q ^ 2 / 2 := by positivity
      by_cases he : x ∈ T
      · rw [ite_eq_left he]
        have hle : corr (W x) q ^ 2 / 2 ≤ 1 := by linarith [corr_sq_le_one (W x) hq ht]
        refine le_trans (pow_le_pow_of_le_one hnn hle hd) ?_
        rw [pow_one]
        linarith [pow_nonneg hδ d]
      rw [ite_eq_right he,zero_add]
      have hl : corr (W x) q ^ 2 < 2 * δ := lt_of_not_ge fun h => he (mem_filter.mpr ⟨hx,h⟩)
      exact pow_le_pow_left₀ hnn (by linarith) _
    _ = (∑ x ∈ T, corr (W x) q ^ 2) + F.card * δ^d := by
      rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr hT,sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add_left hheavy _

end LogRank.GroupEntropy
