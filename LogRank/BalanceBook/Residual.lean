module
public import LogRank.BalanceBook.Prune

/-!
# Restricting to lists

Deleting unsupported pairs has no cost. Deleting the rest is
charged with the original probability, before changing the law.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceBook
open Entropy Entropy.Law MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace

variable {I G : Type} [Fintype G] [Nonempty G]
variable {A : Type} [Fintype I] [Fintype A]

theorem remove (p : Law I) (u : I → G → ℂ) {s T : Finset I} (hs : s ⊆ T)
    (hu : ∀ i ∈ T, 0 < p i → size (u i) = 1) :
    size (mix u p s) ≤ size (mix u p T) + ∑ i ∈ T \ s, p i := by
  have he : mix u p s = mix u p T + mix u (fun i => -p i) (T \ s) := by
    simp only [mix,Complex.ofReal_neg,neg_smul,sum_neg_distrib]
    rw [← sub_eq_add_neg,sum_sdiff_eq_sub hs,sub_sub_cancel]
  rw [he]
  refine (triangle _ _).trans (add_le_add le_rfl ?_)
  refine (size_mix u (fun i => -p i) (T \ s) ?_).trans_eq ?_
  · intro i hi hn
    exact hu _ (mem_sdiff.mp hi).1 (lt_of_le_of_ne (p.nn i)
      (fun he => hn (by rw [← he, neg_zero])))
  exact sum_congr rfl fun i _ => by rw [abs_neg,abs_of_nonneg (p.nn i)]

theorem residual (p : Law I) (u : I → G → ℂ) (B : A → Finset I)
    (t : I → A) (bad : A) (v : A → G → ℂ) (hs : ∀ a, ∀ i ∈ B a, t i = a ∧ a ≠ bad)
    (hu : ∀ i, t i ≠ bad → 0 < p i → size (u i) = 1)
    (hv : ∀ a, a ≠ bad → v a = mix u p (univ.filter fun i => t i = a)) :
    (∑ a, size (mix u p (B a))) ≤ (∑ a, size (v a)) + p.prob (fun i => i ∉ B (t i)) := by
  let C a := (univ.filter (fun i => t i = a)) \ B a
  have hh (a) : size (mix u p (B a)) ≤ size (v a) + ∑ i ∈ C a, p i := by
    by_cases ha : a = bad
    · have he : B a = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => (hs _ _ hi).2 ha
      rw [he,show mix u p ∅ = 0 by simp [mix],zero_size]
      exact add_nonneg (size_nonneg _) (sum_nonneg fun i _ => p.nn _)
    rw [hv a ha]
    refine remove p u (fun i hi => mem_filter.mpr ⟨mem_univ _, (hs a i hi).1⟩) ?_
    intro i hi
    exact hu _ (by rw [(mem_filter.mp hi).2]; exact ha)
  refine (sum_le_sum fun a _ => hh a).trans_eq ?_
  rw [sum_add_distrib,summing t C (fun a i hi => (mem_filter.mp (mem_sdiff.mp hi).1).2),prob]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by
    by_cases hi : i ∈ B (t i) <;> simp [C,hi])

end LogRank.BalanceBook
