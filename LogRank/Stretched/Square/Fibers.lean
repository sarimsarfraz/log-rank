module

public import LogRank.Inventory.Kernel

/-!
# Finite coefficient sums and their ℓ¹ norm

Dropping summands or changing their keys on a small exceptional set
is controlled by the sum of their absolute weights. Further grouping
coefficients can only decrease the norm.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace LogRank.Stretched.Square

variable {I J B : Type} [Fintype J] [DecidableEq J]

def coeff (s : Finset I) (k : I → J) (w : I → ℂ) (z : J) : ℂ :=
  ∑ i ∈ s with k i = z, w i

def mass (s : Finset I) (k : I → J) (w : I → ℂ) : ℝ :=
  ∑ z, ‖coeff s k w z‖

lemma mass_le (s : Finset I) (k : I → J) (w : I → ℂ) :
    mass s k w ≤ ∑ i ∈ s, ‖w i‖ := by
  rw [← sum_fiberwise s k]
  exact sum_le_sum fun _ _ => norm_sum_le _ _

lemma mass_change (s : Finset I) (k : I → J) (u v : I → ℂ) :
    mass s k u ≤ mass s k v + ∑ i ∈ s, ‖u i - v i‖ := by
  refine le_trans ?_ (add_le_add_right (mass_le s k (fun i => u i - v i)) _)
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  unfold coeff
  rw [sum_sub_distrib, add_comm]
  exact norm_le_norm_sub_add _ _

lemma mass_eq {s : Finset I} {k l : I → J} (w : I → ℂ) (he : ∀ i ∈ s, k i = l i) :
    mass s k w = mass s l w := by
  refine sum_congr rfl fun z _ => congrArg norm (sum_congr ?_ fun _ _ => rfl)
  exact filter_congr fun i hi => by rw [he i hi]

lemma mass_coarsen [Fintype B] [DecidableEq B] (s : Finset I) (k : I → B)
    (w : I → ℂ) (f : B → J) : mass s (fun i => f (k i)) w ≤ mass s k w := by
  refine le_trans ?_ (mass_le univ f (coeff s k w))
  refine le_of_eq (sum_congr rfl fun z _ => congrArg norm ?_)
  rw [coeff, sum_filter, ← sum_fiberwise s k, coeff, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : f b = z
  · rw [ite_eq_left hb]
    exact sum_congr rfl fun i hi => ite_eq_left (by rw [(mem_filter.mp hi).2, hb])
  rw [ite_eq_right hb]
  exact sum_eq_zero fun i hi => ite_eq_right (by rw [(mem_filter.mp hi).2]; exact hb)

variable [Fintype I] [DecidableEq I]

lemma mass_drop {s t : Finset I} (h : t ⊆ s) (k : I → J) (w : I → ℂ) :
    mass s k w ≤ mass t k w + ∑ i ∈ univ \ t, ‖w i‖ ∧
    mass t k w ≤ mass s k w + ∑ i ∈ univ \ t, ‖w i‖ := by
  have he (z) : coeff s k w z = coeff (s \ t) k w z + coeff t k w z := by
    simp only [coeff, sum_filter, sum_sdiff h]
  have hb : mass (s \ t) k w ≤ ∑ i ∈ univ \ t, ‖w i‖ :=
    (mass_le _ _ _).trans (sum_le_sum_of_subset_of_nonneg
      (fun _ hi => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩) (fun _ _ _ => norm_nonneg _))
  constructor
  · refine le_trans ?_ (add_le_add_right hb _)
    unfold mass
    rw [← sum_add_distrib]
    exact sum_le_sum fun z _ => by rw [he, add_comm]; exact norm_add_le _ _
  refine le_trans ?_ (add_le_add_right hb _)
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [he]
  exact le_trans (by rw [add_sub_cancel_left] :
    ‖coeff t k w z‖ ≤ ‖coeff (s \ t) k w z + coeff t k w z - coeff (s \ t) k w z‖)
    (norm_sub_le _ _)

/-- Changes in coefficients and in assignment to monomials
are charged separately. -/
lemma mass_transfer {s t : Finset I} {k l : I → J} (u v : I → ℂ) (h : t ⊆ s)
    (he : ∀ i ∈ t, k i = l i) :
    mass s k u ≤ mass univ l v + (∑ i, ‖u i - v i‖) + 2 * ∑ i ∈ univ \ t, ‖v i‖ := by
  have h₁ := (mass_drop h k v).1
  have h₂ := (mass_drop (subset_univ t) l v).2
  rw [mass_eq v he] at h₁
  have h₃ := (mass_change s k u v).trans (add_le_add_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => norm_nonneg (u i - v i))) _)
  linarith only [h₁, h₂, h₃]

end LogRank.Stretched.Square
