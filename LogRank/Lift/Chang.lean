module

public import LogRank.Lift.Matrix
public import LogRank.LiftSpec

/-!
# Large binary spectrum by a multiplicative potential

For a nonempty `T`, keep a positive weight of global mean one with Fourier
support in the generated subgroup. A still-uncovered character with bias
at least one half gives a factor `1 ± χ/4`. This preserves normalization
and raises the average logarithm on `T` by at least `1/24`. The potential
cannot exceed the logarithm of the reciprocal density.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace LogRank.Lift

variable {G : Type} [AddCommGroup G]

/-- Real-valued Walsh characters. -/
def wal (a : AddChar G ℂ) (x : G) : ℝ := (a x).re

section Binary

variable (hG : ∀ x : G, x + x = 0)
include hG

theorem char_sign (a : AddChar G ℂ) (x : G) : a x = 1 ∨ a x = -1 :=
  sq_eq_one_iff.mp (by rw [sq, ← AddChar.map_add_eq_mul, hG, AddChar.map_zero_eq_one])

theorem ofReal_wal (a : AddChar G ℂ) (x : G) : (wal a x : ℂ) = a x := by
  rcases char_sign hG a x with h | h <;> simp [wal, h]

theorem wal_sq (a : AddChar G ℂ) (x : G) : wal a x ^ 2 = 1 := by
  rcases char_sign hG a x with h | h <;> simp [wal, h]

theorem wal_add (a : AddChar G ℂ) (x y : G) : wal a (x+y) = wal a x * wal a y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_wal hG, ofReal_wal hG, ofReal_wal hG,
    AddChar.map_add_eq_mul]

theorem wal_add_char (a b : AddChar G ℂ) (x : G) :
    wal (a + b) x = wal a x * wal b x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_wal hG, ofReal_wal hG, ofReal_wal hG, AddChar.add_apply]

theorem char_neg (a : AddChar G ℂ) : -a = a := by
  apply neg_eq_of_add_eq_zero_left
  ext x : 1
  rw [AddChar.add_apply, ← AddChar.map_add_eq_mul, hG, AddChar.map_zero_eq_one, AddChar.zero_apply]

end Binary

@[simp] theorem wal_zero (a : AddChar G ℂ) : wal a 0 = 1 := by simp [wal]

variable [Fintype G]

theorem wal_sum_zero {a : AddChar G ℂ} (ha : a ≠ 0) : ∑ x, wal a x = 0 := by
  have h := (AddChar.sum_eq_zero_iff_ne_zero.mpr ha)
  simpa [Complex.re_sum, wal] using congrArg Complex.re h

/-- Mean Walsh value on a set. -/
def bias (T : Finset G) (a : AddChar G ℂ) : ℝ := avg (fun x : T ↦ wal a x)

/-- A potential upper bound from `log t ≤ t - 1`. -/
theorem avg_log_upper (T : Finset G) [Nonempty T] {w : G → ℝ}
    (hw : ∀ x, 0 < w x) (hm : ∑ x, w x = Fintype.card G) :
    avg (fun x : T ↦ Real.log (w x)) ≤ Real.log (Fintype.card G / (T.card : ℝ)) := by
  have ht : 0 < (T.card : ℝ) := by
    simpa using (show 0 < (Fintype.card T : ℝ) by positivity)
  let r := (Fintype.card G : ℝ) / T.card
  have hr : 0 < r := by unfold r; positivity
  have hmax : avg (fun x : T ↦ w x) ≤ r := by
    rw [avg, Fintype.card_coe, sum_coe_sort, inv_mul_eq_div]
    have h := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ T)
      (fun i _ _ ↦ (hw i).le)
    exact div_le_div_of_nonneg_right (h.trans_eq hm) ht.le
  have hu (x : T) : Real.log (w x) ≤ r⁻¹ * w x + (Real.log r - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hw x) hr)
    rw [Real.log_div (hw x).ne' hr.ne', ← inv_mul_eq_div] at h
    linarith
  have h := avg_mono hu
  rw [avg_add, avg_mul, avg_const] at h
  refine h.trans ?_
  have hz := mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr hr.le)
  rw [inv_mul_cancel₀ hr.ne'] at hz
  change _ ≤ Real.log r
  linarith

theorem log_quarter {t : ℝ} (h : t = 1 / 4 ∨ t = -(1 / 4)) :
    0 < 1 + t ∧ t - 1 / 12 ≤ Real.log (1 + t) := by
  have ht : 0 < 1 + t := by rcases h with rfl | rfl <;> norm_num
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hlog
  refine ⟨ht, ?_⟩
  rcases h with rfl | rfl <;> norm_num at hlog ⊢ <;> linarith

omit [Fintype G] in
theorem large_bias_factor (hG : ∀ x : G, x+x=0) {T : Finset G} [Nonempty T]
    {a : AddChar G ℂ} (ha : 1 / 2 ≤ |bias T a|) :
    ∃ c : ℝ, (∀ x, 0 < 1 + c * wal a x) ∧
      1 / 24 ≤ avg (fun x : T ↦ Real.log (1 + c * wal a x)) := by
  obtain ⟨c, hc, hbig⟩ : ∃ c : ℝ, (c = 1 / 4 ∨ c = -(1 / 4)) ∧ 1 / 8 ≤ c * bias T a := by
    rcases le_or_gt 0 (bias T a) with h | h
    · rw [abs_of_nonneg h] at ha
      exact ⟨_, Or.inl rfl, by linarith⟩
    · rw [abs_of_neg h] at ha
      exact ⟨_, Or.inr rfl, by linarith⟩
  have hq (x) : c * wal a x = 1 / 4 ∨ c * wal a x = -(1 / 4) := by
    rcases sq_eq_one_iff.mp (wal_sq hG a x) with h | h <;>
      rcases hc with rfl | rfl <;> norm_num [h]
  refine ⟨c, fun x ↦ (log_quarter (hq x)).1, ?_⟩
  have hu := avg_mono (fun x : T ↦ (log_quarter (hq x)).2)
  simp only [sub_eq_add_neg, avg_add, avg_mul, avg_const] at hu
  unfold bias at hbig
  linarith

def Admissible (T : Finset G) (B : Finset (AddChar G ℂ)) : Prop :=
  ∃ w : G → ℝ, (∀ x, 0 < w x) ∧ (∑ x, w x = Fintype.card G) ∧
    (∀ a ∉ AddSubgroup.closure (B : Set (AddChar G ℂ)), ∑ x, w x * wal a x = 0) ∧
    (B.card : ℝ) / 24 ≤ avg (fun x : T ↦ Real.log (w x))

theorem admissible_empty (T : Finset G) : Admissible T ∅ := by
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp, ?_, by simp [avg]⟩
  intro a ha
  have hn : a ≠ 0 := by
    rintro rfl
    exact ha (AddSubgroup.zero_mem _)
  simpa using wal_sum_zero hn

theorem Admissible.enlarge (hG : ∀ x : G, x+x=0) {T : Finset G} [Nonempty T]
    {B : Finset (AddChar G ℂ)} (hB : Admissible T B)
    {a : AddChar G ℂ} (ha : a ∉ AddSubgroup.closure (B : Set (AddChar G ℂ)))
    (hb : 1 / 2 ≤ |bias T a|) : Admissible T (insert a B) := by
  obtain ⟨w, hw, hm, hs, hl⟩ := hB
  obtain ⟨c, hc, hbig⟩ := large_bias_factor hG hb
  have han : a ∉ B := fun h ↦ ha (AddSubgroup.subset_closure h)
  refine ⟨fun x ↦ w x * (1 + c * wal a x), fun x ↦ mul_pos (hw x) (hc x), ?_, ?_, ?_⟩
  · have hd (x) : w x * (1 + c * wal a x) = w x + c * (w x * wal a x) := by ring
    simp only [hd, sum_add_distrib, ← mul_sum, hs a ha, hm, mul_zero, add_zero]
  · intro b hbn
    let H := AddSubgroup.closure ((insert a B : Finset _) : Set (AddChar G ℂ))
    have hle : AddSubgroup.closure (B : Set (AddChar G ℂ)) ≤ H :=
      AddSubgroup.closure_mono (coe_subset.mpr (subset_insert a B))
    have haH : a ∈ H := AddSubgroup.subset_closure (mem_insert_self _ _)
    have hbn' : b ∉ AddSubgroup.closure (B : Set (AddChar G ℂ)) := fun h ↦ hbn (hle h)
    have ht : b+a ∉ AddSubgroup.closure (B : Set (AddChar G ℂ)) := by
      intro h
      apply hbn
      simpa only [add_sub_cancel_right] using H.sub_mem (hle h) haH
    have hd (x) : w x * (1 + c * wal a x) * wal b x =
        w x * wal b x + c * (w x * wal (b + a) x) := by
      rw [wal_add_char hG]
      ring
    simp only [hd, sum_add_distrib, ← mul_sum, hs b hbn', hs (b+a) ht, mul_zero, add_zero]
  · have hd (x : T) := Real.log_mul (hw x).ne' (hc x).ne'
    simp only [hd, avg_add, card_insert_of_notMem han, Nat.cast_add, Nat.cast_one]
    linarith

/-- Chang's bound at threshold `1/2`. The generators need not form a basis. -/
theorem chang (hG : ∀ x : G, x+x=0) (T : Finset G) [Nonempty T] :
    ∃ B : Finset (AddChar G ℂ),
      (B.card : ℝ) ≤ 24 * Real.log (Fintype.card G / (T.card : ℝ)) ∧
      ∀ a : AddChar G ℂ, 1 / 2 ≤ |bias T a| →
        a ∈ AddSubgroup.closure (B : Set (AddChar G ℂ)) := by
  let candidates := univ.filter (Admissible T)
  have h0 : (∅ : Finset (AddChar G ℂ)) ∈ candidates :=
    mem_filter.mpr ⟨mem_univ _, admissible_empty T⟩
  obtain ⟨B, hB, hmax⟩ := candidates.exists_max_image Finset.card ⟨_, h0⟩
  have ha := (mem_filter.mp hB).2
  refine ⟨B, ?_, fun a hb ↦ ?_⟩
  · obtain ⟨w, hw, hm, _, hl⟩ := ha
    linarith [avg_log_upper T hw hm]
  · by_contra hn
    have hnew : insert a B ∈ candidates :=
      mem_filter.mpr ⟨mem_univ _, ha.enlarge hG hn hb⟩
    have h := hmax _ hnew
    rw [card_insert_of_notMem (fun h ↦ hn (AddSubgroup.subset_closure h))] at h
    omega

end LogRank.Lift
