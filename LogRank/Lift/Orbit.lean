module

public import LogRank.Lift.Matrix

/-!
# Dense families of simultaneous translates

An averaging argument over all ambient tuples, including tuples outside
the sample set. The proof works without assuming that the translation
action is free.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace LogRank.Lift

variable {G : Type} [AddCommGroup G] [Fintype G] {k : ℕ}

theorem translated_family {V : Finset (Fin k → G)} (hv : V.Nonempty) :
    ∃ x ∈ V, ∃ T : Finset G, T.Nonempty ∧
      Fintype.card G * V.card ≤ T.card * Fintype.card G ^ k ∧
      ∀ h ∈ T, (fun i ↦ h + x i) ∈ V := by
  let shiftBy := fun h : G ↦ Equiv.addLeft (fun _ : Fin k ↦ h)
  let fiber := fun x ↦ univ.filter (fun h ↦ shiftBy h x ∈ V)
  obtain ⟨a, _, hmax⟩ := univ.exists_max_image (fun x ↦ (fiber x).card) univ_nonempty
  have hc (h : G) : (∑ x, if shiftBy h x ∈ V then 1 else 0) = V.card := by
    rw [Equiv.sum_comp (shiftBy h) (fun x ↦ if x ∈ V then (1 : ℕ) else 0),
      ← card_filter, filter_mem_eq_inter, univ_inter]
  have hle : Fintype.card G * V.card ≤ (fiber a).card * Fintype.card G ^ k := by
    calc
      _ = ∑ x, (fiber x).card := by
        simp only [fiber, card_filter]
        rw [sum_comm]
        simp only [hc, sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ _x : Fin k → G, (fiber a).card := sum_le_sum hmax
      _ = _ := by simp [mul_comm]
  have hne : (fiber a).Nonempty := by
    have hp := lt_of_lt_of_le (Nat.mul_pos Fintype.card_pos (card_pos.mpr hv)) hle
    exact card_pos.mp (Nat.pos_of_mul_pos_right hp)
  obtain ⟨b, hb⟩ := hne
  let diff : G → G := fun t ↦ t-b
  have hi : Function.Injective diff := fun _ _ h ↦ sub_left_injective (b := b) h
  refine ⟨shiftBy b a, (mem_filter.mp hb).2, (fiber a).image diff,
    ⟨_, mem_image_of_mem _ hb⟩, ?_, ?_⟩
  · rwa [card_image_of_injective _ hi]
  · intro h hh
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hh
    have he : (fun i ↦ diff t + shiftBy b a i) = shiftBy t a := by
      funext i
      change t - b + (b + a i) = t + a i
      rw [← add_assoc, sub_add_cancel]
    rw [he]
    exact (mem_filter.mp ht).2

theorem dense_translates (X : Finset G) [Nonempty X] {U : Finset (Fin k → X)}
    (hu : Fintype.card (Fin k → X) ≤ 2 * U.card) :
    ∃ x ∈ U, ∃ T : Finset G, T.Nonempty ∧
      Fintype.card G * X.card ^ k ≤ 2 * T.card * Fintype.card G ^ k ∧
      ∀ h ∈ T, ∃ y ∈ U, ∀ i, (y i : G) = h + (x i : G) := by
  let embed := fun (x : Fin k → X) i ↦ (x i : G)
  have hi : Function.Injective embed := by
    intro x y h
    funext i
    exact Subtype.ext (congrFun h i)
  have hn : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu))
  obtain ⟨x', hx', T, ht, hle, hT⟩ := translated_family (hn.image embed)
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
  refine ⟨x, hx, T, ht, ?_, fun h hh ↦ ?_⟩
  · rw [card_image_of_injective _ hi] at hle
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hu
    calc
      _ ≤ Fintype.card G * (2 * U.card) := Nat.mul_le_mul_left _ hu
      _ = 2 * (Fintype.card G * U.card) := by ring
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hle
  · obtain ⟨y, hy, he⟩ := mem_image.mp (hT h hh)
    exact ⟨y, hy, fun i ↦ congrFun he i⟩

theorem log_translate_bound (X T : Finset G) [Nonempty X] [Nonempty T]
    (h : Fintype.card G * X.card ^ k ≤ 2 * T.card * Fintype.card G ^ k) :
    Real.log (Fintype.card G / (T.card : ℝ)) ≤
      Real.log 2 + k * Real.log (Fintype.card G / (X.card : ℝ)) := by
  have hx : 0 < (X.card : ℝ) := by
    simpa using (show 0 < (Fintype.card X : ℝ) by positivity)
  have ht : 0 < (T.card : ℝ) := by
    simpa using (show 0 < (Fintype.card T : ℝ) by positivity)
  have hr : Fintype.card G / (T.card : ℝ) ≤ 2 * (Fintype.card G / (X.card : ℝ)) ^ k := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ ht (by positivity)]
    have hh : (Fintype.card G : ℝ) * (X.card : ℝ) ^ k ≤
        2 * (T.card : ℝ) * (Fintype.card G : ℝ) ^ k := by exact_mod_cast h
    exact hh.trans_eq (by ring)
  have hl := Real.log_le_log (by positivity) hr
  rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl

end LogRank.Lift
