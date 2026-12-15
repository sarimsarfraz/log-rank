module

public import LogRank.GroupEntropy.Affinity

/-!
# Overlap paid for by local costs

A pair of channels on the same input law can overlap only through
pairs of source points with combined cost at least one. Their squared
affinity is at most four times the expected cost.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Entropy Entropy.Law Finset Real
open scoped Classical

variable {A : Type} [Fintype A]

theorem aff_sq_overlap (p q : Law A) :
    aff p q ^ 2 ≤ 2 * ∑ z, min (p z) (q z) := by
  have hmin (z : A) (_ : z ∈ univ) : 0 ≤ min (p z) (q z) := le_min (p.nn z) (q.nn z)
  have hmax (z : A) (_ : z ∈ univ) : 0 ≤ max (p z) (q z) := (p.nn z).trans (le_max_left _ _)
  have h : (∑ z, max (p z) (q z)) ≤ 2 := by
    calc
      _ ≤ ∑ z, (p z + q z) := sum_le_sum fun z _ => max_le
        (le_add_of_nonneg_right (q.nn z)) (le_add_of_nonneg_left (p.nn z))
      _ = 2 := by rw [sum_add_distrib,p.total,q.total]; norm_num
  unfold aff corr
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ hmin hmax ?_).trans ?_
  · intro z _
    rw [mul_pow,sq_sqrt (p.nn z),sq_sqrt (q.nn z),min_mul_max]
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left h (sum_nonneg hmin)

private theorem cost_min (r s c : A → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hc : ∀ a, 0 < r a ∨ 0 < s a → 0 ≤ c a)
    (h : ∀ a b, 0 < r a → 0 < s b → 1 ≤ c a + c b) :
    min (∑ a, r a) (∑ a, s a) ≤ (∑ a, r a * c a) + (∑ a, s a * c a) := by
  let x := ∑ a, r a
  let y := ∑ a, s a
  let u := ∑ a, r a * c a
  let v := ∑ a, s a * c a
  have hx : 0 ≤ x := sum_nonneg fun a _ => hr a
  have hy : 0 ≤ y := sum_nonneg fun a _ => hs a
  have hu : 0 ≤ u := by
    refine sum_nonneg fun a _ => ?_
    rcases (hr a).eq_or_lt with ha|ha
    · simp [← ha]
    exact mul_nonneg ha.le (hc a (.inl ha))
  have hv : 0 ≤ v := by
    refine sum_nonneg fun b _ => ?_
    rcases (hs b).eq_or_lt with hb|hb
    · simp [← hb]
    exact mul_nonneg hb.le (hc b (.inr hb))
  have hxy : x * y ≤ u * y + x * v := by
    dsimp only [x,y,u,v]
    simp only [sum_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun b _ => sum_le_sum fun a _ => ?_
    rcases (hr a).eq_or_lt with ha|ha
    · simp [← ha]
    rcases (hs b).eq_or_lt with hb|hb
    · simp [← hb]
    linarith [mul_le_mul_of_nonneg_left (h a b ha hb) (mul_pos ha hb).le]
  change min x y ≤ u + v
  by_cases hmax : 0 < max x y
  · apply le_of_mul_le_mul_right _ hmax
    rw [min_mul_max,add_mul]
    exact hxy.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
      (by rw [mul_comm x]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hv))
  exact (min_le_left x y).trans ((le_max_left x y).trans
    ((not_lt.mp hmax).trans (add_nonneg hu hv)))

theorem cost_aff (w : Law A) (K L : A → Law A) (c : A → ℝ)
    (hc : ∀ a, 0 < w a → 0 ≤ c a)
    (h : ∀ a b z, 0 < w a → 0 < w b → 0 < K a z → 0 < L b z → 1 ≤ c a + c b) :
    aff (w.bind K) (w.bind L) ^ 2 ≤ 4 * w.E c := by
  let cost := fun (M : A → Law A) z => ∑ a, w a * M a z * c a
  have hcost (M : A → Law A) : (∑ z, cost M z) = w.E c := by
    unfold cost
    rw [sum_comm]
    simp only [← sum_mul,← mul_sum,Law.total,mul_one,E]
  have hmin (z : A) :
      min (w.bind K z) (w.bind L z) ≤ cost K z + cost L z := by
    refine cost_min (fun a => w a * K a z) (fun b => w b * L b z) c
      (fun a => mul_nonneg (w.nn a) ((K a).nn z)) (fun b => mul_nonneg (w.nn b) ((L b).nn z))
      (fun a ha => hc a ?_) (fun a b ha hb => ?_)
    · rcases ha with ha|ha
      · exact pos_of_mul_pos_left ha ((K a).nn z)
      exact pos_of_mul_pos_left ha ((L a).nn z)
    exact h a b z (pos_of_mul_pos_left ha ((K a).nn z)) (pos_of_mul_pos_left hb ((L b).nn z))
      (pos_of_mul_pos_right ha (w.nn a)) (pos_of_mul_pos_right hb (w.nn b))
  refine (aff_sq_overlap _ _).trans ?_
  have hh := sum_le_sum (s := univ) (fun z _ => hmin z)
  rw [sum_add_distrib,hcost,hcost] at hh
  linarith

end LogRank.GroupEntropy
