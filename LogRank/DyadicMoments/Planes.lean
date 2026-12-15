module
public import LogRank.DyadicMoments.Power

/-! A centered convolution power of an involution has only two spectral values. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Moments
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park.Many

variable {G : Type} [AddCommGroup G] [Fintype G]

def unit (a : G) : ℝ := if a = 0 then 1 else 0

variable {c : G → ℝ}

lemma unit_sum (c : G → ℝ) (h : G) : ∑ a, c a * unit (h-a) = c h := by
  simp only [unit,sub_eq_zero,mul_ite,mul_one,mul_zero]
  simp

lemma eigen (hc : ∀ h, ∑ a, c a * c (h-a) = unit h) {s : ℝ} (hs : s^2 = 1)
    (h : G) :
    (∑ a, cut c a * (unit (h-a) + s*c (h-a))) = (s-c 0)*(unit h + s*c h) := by
  rw [cut_split c (fun a => unit (h-a) + s*c (h-a)),sub_zero]
  simp_rw [mul_add,← mul_assoc, mul_comm _ s, mul_assoc]
  rw [sum_add_distrib,unit_sum,← mul_sum,hc]
  linear_combination -c h * hs

theorem power_cut (hc : ∀ h, ∑ a, c a * c (h-a) = unit h)
    (m : ℕ) (h : G) :
    power (cut c) m h =
      ((1 - c 0)^m * (unit h + c h) + (-1 - c 0)^m * (unit h - c h))/2 := by
  induction m generalizing h with
  | zero =>
    rw [power_zero]
    change unit h = _
    ring
  | succ m ih =>
    have hp := eigen hc (show (1:ℝ)^2 = 1 by norm_num) h
    have hn := eigen hc (show (-1:ℝ)^2 = 1 by norm_num) h
    simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at hp hn
    rw [power_succ]
    simp_rw [ih]
    calc
      _ = ((1 - c 0)^m * (∑ a, cut c a * (unit (h-a) + c (h-a))) +
           (-1 - c 0)^m * (∑ a, cut c a * (unit (h-a) - c (h-a))))/2 := by
          rw [mul_sum,mul_sum,← sum_add_distrib,sum_div]
          exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hp,hn,pow_succ,pow_succ]; ring

lemma even_lower {m : ℕ} (hc : ∀ h, ∑ a, c a * c (h-a) = unit h)
    (hm : Even m) (h₀ : (c 0)^2 ≤ 1) :
    (1 - (c 0)^2)/4 ≤ power (cut c) m 0 := by
  rw [power_cut hc,unit,ite_eq_left rfl]
  have h₁ : -1 ≤ c 0 := by nlinarith
  have h₂ : c 0 ≤ 1 := by nlinarith
  rcases le_total (c 0) 0 with hh|hh
  · have hp := one_le_pow₀ (show 1 ≤ 1-c 0 by linarith) (n := m)
    nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ 1+c 0 by linarith),
      mul_nonneg (hm.pow_nonneg (-1-c 0)) (sub_nonneg.mpr h₂),sq_nonneg (1+c 0)]
  · rw [show -1 - c 0 = -(1+c 0) by ring,hm.neg_pow]
    have hp := one_le_pow₀ (show 1 ≤ 1+c 0 by linarith) (n := m)
    nlinarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h₂),
      mul_nonneg (hm.pow_nonneg (1-c 0)) (show 0 ≤ 1+c 0 by linarith),sq_nonneg (1-c 0)]

end LogRank.Dyadic.Moments
