module
public import LogRank.Ordered.Probe
public import LogRank.OrderedVector.Main

/-! Distinctness is a determinant test of degree k−1. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable [Module ℝ E]

private lemma separate_point (z : Fin k → E) (ht : k-1 ≤ t) (hz : Function.Injective z)
    (i : Fin k) :
    ∃ p : Fin t → Probe E, (∏ a, observe (p a) (z i)) ≠ 0 ∧
      ∀ j, j ≠ i → (∏ a, observe (p a) (z j)) = 0 := by
  obtain ⟨L,hL⟩ := separate ℝ (univ.image z)
  let I := univ.erase i
  have hi : Fintype.card I ≤ Fintype.card (Fin t) := by
    rw [Fintype.card_coe,show I = univ.erase i by rfl,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,Fintype.card_fin]
    exact ht
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hi
  let g : I → Probe E := fun a => (L,-L (z a))
  let w : Fin t → Probe E := fun _ => (0,1)
  refine ⟨Function.extend e g w,prod_ne_zero_iff.mpr ?_,?_⟩
  · intro a _
    by_cases he : ∃ j, e j = a
    · obtain ⟨j,rfl⟩ := he
      rw [e.injective.extend_apply]
      change L (z i) + -L (z j) ≠ 0
      rw [← sub_eq_add_neg]
      refine sub_ne_zero.mpr fun hh => (mem_erase.mp j.property).1 ?_
      exact hz (hL (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _)) hh.symm)
    rw [Function.extend_apply' g w a he]
    simp [observe,w]
  · intro j hj
    let j' : I := ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩
    apply prod_eq_zero (mem_univ (e j'))
    rw [e.injective.extend_apply]
    exact add_neg_cancel (L (z j))

theorem distinct_probe (z : Fin k → E) (ht : k-1 ≤ t) :
    Function.Injective z ↔ ∃ p : Fin k → Fin t → Probe E, (evaluated p z).det ≠ 0 := by
  constructor
  · intro hz
    choose p hp hp' using separate_point z ht hz
    refine ⟨p,?_⟩
    have he : evaluated p z = Matrix.diagonal (fun i => ∏ a, observe (p i a) (z i)) := by
      ext i j
      rw [evaluated,Matrix.of_apply,Matrix.diagonal_apply]
      split
      · subst j
        rfl
      · exact hp' _ _ (Ne.symm ‹_›)
    rw [he,Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => hp i
  rintro ⟨p,hp⟩ i j hij
  by_contra he
  exact hp (Matrix.det_zero_of_column_eq he fun a => by simp [evaluated,hij])

end LogRank.Ordered
