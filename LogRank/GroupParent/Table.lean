module

public import LogRank.GroupShared
public import LogRank.Parent.Table

/-! Hiding inputs in a product table in a commutative monoid. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupParent

open Parent

variable {A M I R : Type} [AddCommMonoid M] [Fintype I] [Fintype R] [DecidableEq R]
  (key : A → M)

def keyTotal (T : R → I → A) : M := ∑ r, ∑ i, key (T r i)

/-- The untouched entries are the same for both tuples. Writing them
explicitly avoids cancelling the overwritten entries. -/
lemma keyTotal_hide (s : I → R) (x : I → A) (T : R → I → A) :
    keyTotal key (hide s x T) =
      (∑ i, key (x i)) + ∑ i, ∑ r ∈ univ.erase (s i), key (T r i) := by
  unfold keyTotal
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← add_sum_erase _ _ (mem_univ (s i))]
  congr 1
  · simp [hide]
  · exact sum_congr rfl fun r hr => by simp [hide, (mem_erase.mp hr).1]

lemma keyTotal_hide_eq (s : I → R) (x y : I → A) (T : R → I → A)
    (h : ∑ i, key (x i) = ∑ i, key (y i)) :
    keyTotal key (hide s x T) = keyTotal key (hide s y T) := by
  rw [keyTotal_hide, keyTotal_hide, h]

@[simp] lemma keyTotal_move (s t : I → R) (T : R → I → A) :
    keyTotal key (move s t T) = keyTotal key T := by
  unfold keyTotal
  rw [sum_comm, sum_comm (f := fun r i => key (T r i))]
  exact sum_congr rfl fun i _ =>
    Equiv.sum_comp (Equiv.swap (s i) (t i)) (fun r => key (T r i))

lemma key_avg_read_move [Fintype A] [DecidableEq I] (ν : A → ℝ) (s t : I → R)
    (F : (I → A) → M → ℝ) :
    avg (tableLaw ν) (fun T => F (read s T) (keyTotal key T)) =
      avg (tableLaw ν) (fun T => F (read t T) (keyTotal key T)) := by
  rw [← avg_equiv (move s t) (tableLaw ν)
    (fun T => F (read s T) (keyTotal key T)) (tableLaw_move ν s t)]
  simp only [read_move, keyTotal_move]

end LogRank.GroupParent
