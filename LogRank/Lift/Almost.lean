module

public import LogRank.Lift.Shift
public import LogRank.Lift.Orbit
public import LogRank.Lift.Sampling

/-!
# Almost-periods for a dense Walsh restriction

A good tuple approximates the projected energy simultaneously on every
Walsh row. A translate that is still good thus gives an almost-period.
The argument is one-sided because only a lower bound at the origin is needed.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Classical

namespace LogRank.Lift

variable {G ι : Type} [AddCommGroup G] [Fintype ι] {k p : ℕ}

/-- The average of the projection conjugated by rows of the restriction. -/
def meanShift (a : ι → AddChar G ℂ) (P : Matrix ι ι ℝ) (X : Finset G) :=
  mavg (fun x : X ↦ shift a x P)

section Binary

variable (hG : ∀ x : G, x+x=0) (a : ι → AddChar G ℂ)
include hG

theorem meanShift_trace (P : Matrix ι ι ℝ) (X : Finset G) [Nonempty X] :
    (meanShift a P X).trace = P.trace := by
  simp only [meanShift, mavg_trace, shift_trace hG, avg_const]

theorem meanShift_zero (P : Matrix ι ι ℝ) (X : Finset G) [Nonempty X]
    (hP : ∀ x : X, P *ᵥ (walsh a X).row x = (walsh a X).row x) :
    value a (meanShift a P X) 0 = Fintype.card ι := by
  have h (x : X) : value a P x = Fintype.card ι := by
    have hx : P *ᵥ row a x = row a x := hP x
    rw [value, hx, row_len hG]
  simp only [meanShift, value_mavg, value_shift hG, add_zero, h, avg_const]

theorem good_sample_value (P A : Matrix ι ι ℝ) {X : Finset G}
    {x : Fin k → X} {t : ℝ} (ht : 0 ≤ t) (hx : OpLE (∑ i, (shift a (x i) P - A)) t)
    (z : G) :
    |(∑ i, value a P ((x i : G)+z)) - k * value a A z| ≤ t * Fintype.card ι := by
  have h := value_abs_le hG a z ht hx
  rw [value_sum] at h
  simpa only [value_sub, value_shift hG, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] using h

theorem good_sample_translate (P A : Matrix ι ι ℝ) {X : Finset G}
    {x y : Fin k → X} {h : G} (he : ∀ i, (y i : G) = h + (x i : G)) (hk : 0 < k)
    (hx : OpLE (∑ i, (shift a (x i) P - A)) ((k : ℝ) / (32 * p)))
    (hy : OpLE (∑ i, (shift a (y i) P - A)) ((k : ℝ) / (32 * p))) (z : G) :
    value a A z - Fintype.card ι / (16 * (p : ℝ)) ≤ value a A (h+z) := by
  have h1 := (abs_le.mp (good_sample_value hG a P A (by positivity) hx (h+z))).2
  have h2 := (abs_le.mp (good_sample_value hG a P A (by positivity) hy z)).1
  have he' (i) : (y i : G) + z = (x i : G) + (h+z) := by
    rw [he, add_comm h, add_assoc]
  simp only [he'] at h2
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) by positivity)
  have heq : (k : ℝ) * (Fintype.card ι / (16 * (p : ℝ))) =
      2 * ((k : ℝ) / (32 * p) * Fintype.card ι) := by
    rw [show (32 : ℝ) * p = 2 * (16 * p) by ring, div_mul_eq_div_div]
    ring
  linarith

variable [Fintype G]

theorem almost_periods (P : Matrix ι ι ℝ) (hP : PositiveContraction P)
    (X : Finset G) [Nonempty X] (j : ℕ) (hp : p = 2 ^ j)
    (hr : 2 * (Fintype.card ι : ℝ) ≤ 2 ^ p) (hpk : p ≤ k)
    (hk : 8192 * Real.exp 1 * (p : ℝ) ^ 3 ≤ k) :
    ∃ T : Finset G, T.Nonempty ∧
      Real.log (Fintype.card G / (T.card : ℝ)) ≤
        Real.log 2 + k * Real.log (Fintype.card G / (X.card : ℝ)) ∧
      ∀ h ∈ T, ∀ z, value a (meanShift a P X) z - Fintype.card ι / (16 * (p : ℝ)) ≤
        value a (meanShift a P X) (h+z) := by
  have hk0 : 0 < k := lt_of_lt_of_le (by rw [hp]; positivity) hpk
  obtain ⟨U, hu, hgood⟩ := sample_half (fun x : X ↦ shift a x P)
    (fun x ↦ (hP.shifted hG a x).symm) (fun x ↦ (hP.shifted hG a x).op) j hp hr hpk hk
  obtain ⟨x, hx, T, hT, hsize, htr⟩ := dense_translates X hu
  let : Nonempty T := hT.to_subtype
  refine ⟨T, hT, log_translate_bound X T hsize, fun h hh ↦ ?_⟩
  obtain ⟨y, hy, he⟩ := htr h hh
  exact good_sample_translate hG a P _ he hk0 (hgood x hx) (hgood y hy)

end Binary

theorem smoothing_error {r : ℕ} (hp : 0 < p) (hr : 16 * (r : ℝ) ≤ 2 ^ p) :
    (p : ℝ) * (r / (16 * (p : ℝ))) + (r : ℝ)^2 * (1/2)^p ≤ r / (8 : ℝ) := by
  have he : (p : ℝ) * (r / (16 * (p : ℝ))) = r / (16 : ℝ) := by field_simp
  have h : (r : ℝ)^2 * (1/2)^p ≤ r / (16 : ℝ) := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    calc
      _ = (r : ℝ) * (16 * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
  linarith

/-- Walsh projection with explicit parameters, at error `r/8`. -/
theorem projection_step [Fintype G] (hG : ∀ x : G, x+x=0) (a : ι → AddChar G ℂ)
    (X : Finset G) [Nonempty X] (j : ℕ) (hp : p = 2 ^ j)
    (hr : 16 * (Fintype.card ι : ℝ) ≤ 2 ^ p) (hpk : p ≤ k)
    (hk : 8192 * Real.exp 1 * (p : ℝ) ^ 3 ≤ k) :
    ∃ B : Finset (AddChar G ℂ),
      (B.card : ℝ) ≤ 24 * (Real.log 2 + k * Real.log (Fintype.card G / (X.card : ℝ))) ∧
      ((univ.image (fun i ↦ QuotientAddGroup.mk'
          (AddSubgroup.closure (B : Set (AddChar G ℂ))) (a i))).card : ℝ) ≤
        (walsh a X).rank + Fintype.card ι / (8 : ℝ) := by
  obtain ⟨P, hP, htrace, hfix⟩ := projection_exists (walsh a X)
  have hr' : 2 * (Fintype.card ι : ℝ) ≤ 2 ^ p := by linarith
  obtain ⟨T, ht, hl, hT⟩ := almost_periods hG a P hP X j hp hr' hpk hk
  let : Nonempty T := ht.to_subtype
  obtain ⟨B, hb, hH⟩ := chang hG T
  refine ⟨B, hb.trans (mul_le_mul_of_nonneg_left hl (by norm_num)), ?_⟩
  have hpos : PositiveContraction (meanShift a P X) :=
    .average (fun x : X ↦ hP.shifted hG a x)
  have hq := smooth_quotient hG a T hpos (meanShift_zero hG a P X hfix) hT _ hH p
  rw [meanShift_trace hG, htrace] at hq
  linarith [smoothing_error (by rw [hp]; positivity) hr]

end LogRank.Lift
