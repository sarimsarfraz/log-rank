module

public import LogRank.GroupShared
public import LogRank.Parent.Law

/-! Resample from the product distribution restricted to a regular pair
fiber. On irregular inputs and null fibers the kernel is zero. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

open Parent

variable {A M : Type} [Fintype A] [AddCommMonoid M] (key : A → M) (p : A → ℝ)
  (regular : A → A → Prop)

def fiberWeight (r : M) (a b : A) : ℝ :=
  if regular a b ∧ key a + key b = r then p a * p b else 0

def fiberMass (r : M) : ℝ := ∑ a, ∑ b, fiberWeight key p regular r a b

def reference (a b u v : A) : ℝ :=
  if regular a b then
    fiberWeight key p regular (key a + key b) u v / fiberMass key p regular (key a + key b)
  else 0

variable {p}

lemma fiberWeight_nn (hp : IsLaw p) (r : M) (a b : A) :
    0 ≤ fiberWeight key p regular r a b := by
  unfold fiberWeight
  split
  · exact mul_nonneg (hp.1 _) (hp.1 _)
  exact le_rfl

lemma fiberMass_nn (hp : IsLaw p) (r : M) : 0 ≤ fiberMass key p regular r :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => fiberWeight_nn key regular hp _ _ _

lemma fiberMass_pos (hp : IsLaw p) {a b : A} (hr : regular a b) (ha : 0 < p a) (hb : 0 < p b) :
    0 < fiberMass key p regular (key a + key b) := by
  let r := key a + key b
  have hn := fiberWeight_nn key regular hp r
  calc
    _ < fiberWeight key p regular r a b := by simpa [fiberWeight, hr, r] using mul_pos ha hb
    _ ≤ ∑ v, fiberWeight key p regular r a v := single_le_sum (fun v _ => hn a v) (mem_univ b)
    _ ≤ ∑ u, ∑ v, fiberWeight key p regular r u v :=
      single_le_sum (fun u _ => sum_nonneg fun v _ => hn u v) (mem_univ a)

lemma reference_row (p : A → ℝ) (a b : A) :
    (∑ u, ∑ v, reference key p regular a b u v) =
      if regular a b ∧ fiberMass key p regular (key a + key b) ≠ 0 then (1 : ℝ) else 0 := by
  by_cases hr : regular a b
  · simp only [reference, hr, ite_true, true_and, div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    change fiberMass key p regular (key a + key b) / fiberMass key p regular (key a + key b) = _
    by_cases hm : fiberMass key p regular (key a + key b) = 0
    · simp [hm]
    simp [hm]
  simp [reference, hr]

lemma reference_balance (p : A → ℝ) (a b u v : A) :
    p a * p b * reference key p regular a b u v =
      p u * p v * reference key p regular u v a b := by
  by_cases ha : regular a b <;> by_cases hu : regular u v
  · by_cases he : key a + key b = key u + key v
    · simp only [reference, fiberWeight, ha, hu, he, and_self, ite_true, mul_div_assoc']
      ring
    · simp [reference, fiberWeight, ha, hu, he, Ne.symm he]
  all_goals simp [reference, fiberWeight, ha, hu]

lemma reference_support {a b u v : A} (h : reference key p regular a b u v ≠ 0) :
    regular a b ∧ regular u v ∧ key a + key b = key u + key v := by
  by_cases ha : regular a b
  · by_cases hu : regular u v ∧ key u + key v = key a + key b
    · exact ⟨ha, hu.1, hu.2.symm⟩
    · simp [reference, ha, fiberWeight, hu] at h
  · simp [reference, ha] at h

theorem reference_swap (hp : IsLaw p) : KeySwap key p (reference key p regular) := by
  have hrow (a b : A) : (∑ u, ∑ v, reference key p regular a b u v) ≤ 1 := by
    rw [reference_row]
    split <;> simp
  refine ⟨?_, hrow, ?_, fun _ _ _ _ h => (reference_support key regular h).2.2⟩
  · intro a b u v
    unfold reference
    split
    · exact div_nonneg (fiberWeight_nn key regular hp _ _ _) (fiberMass_nn key regular hp _)
    exact le_rfl
  intro u v
  simp only [reference_balance key regular p _ _ u v, ← mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg (hp.1 _) (hp.1 _)) (hrow _ _)

lemma reference_law (hp : IsLaw p) {a b : A} (hr : regular a b) (ha : 0 < p a) (hb : 0 < p b) :
    IsLaw (joint (reference key p regular a b)) := by
  apply law_joint ((reference_swap key regular hp).nonneg _ _)
  rw [reference_row, ite_eq_left ⟨hr, (fiberMass_pos key regular hp hr ha hb).ne'⟩]

end LogRank.GroupFusion
