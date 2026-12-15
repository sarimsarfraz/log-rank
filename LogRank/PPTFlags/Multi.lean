module
public import LogRank.PPTFlags.Extend

/-!
# Attainable scores for several groups

The same local map acts on every copy within a group, so the
corresponding factors in each product state stay identical.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X A I J : Type} {B S R : X → Type}
variable [Fintype A] [Fintype I] [Fintype J] [Fintype X] [DecidableEq X]
  [∀ j, Fintype (B j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

def remove_state (G : State (System A (Flagged B) S))
    (h : G.A ∈ convexHull ℝ (powers A (Flagged B) S)) : State (System A B S) where
  A := remove G.A
  psd := (separable_density (remove_powers h)).1
  tr := (separable_density (remove_powers h)).2

lemma remove_state_left (G : State (System A (Flagged B) S))
    (h : G.A ∈ convexHull ℝ (powers A (Flagged B) S)) :
    (remove_state G h).leftMarg = G.leftMarg :=
  State.ext (remove_left G.A)

lemma remove_state_right (G : State (System A (Flagged B) S))
    (h : G.A ∈ convexHull ℝ (powers A (Flagged B) S)) (j : X) (s : S j) :
    (one (remove_state G h) j s).rightMarg = Flags.remove_state (one G j s).rightMarg :=
  State.ext (remove_right G.A j s)

theorem attainable (T : Mat (System A B S)) (α : State A)
    (β : ∀ j, S j → State (B j)) (r : ℝ) :
    (∃ G : State (System A (Flagged B) S),
      G.A ∈ convexHull ℝ (powers A (Flagged B) S) ∧ G.leftMarg = α ∧
      (∀ j s, Flags.remove_state (one G j s).rightMarg = β j s) ∧
      Mirror.readout (lift T) G.A = r) ↔
    ∃ G : State (System A B S), G.A ∈ convexHull ℝ (powers A B S) ∧
      G.leftMarg = α ∧ (∀ j s, (one G j s).rightMarg = β j s) ∧
      Mirror.readout T G.A = r := by
  constructor
  · rintro ⟨G,h,hα,hβ,he⟩
    exact ⟨remove_state G h,remove_powers h,(remove_state_left G h).trans hα,
      fun j s => (remove_state_right G h j s).trans (hβ j s),(remove_score _ _).trans he⟩
  · rintro ⟨G,h,hα,hβ,he⟩
    refine ⟨Sites.initialize G,?_,(initialize_left G).trans hα,
      fun j s => (State.ext (initialize_right G j s)).trans (hβ j s),
      (initialize_score _ _).trans he⟩
    rw [initialize_A]
    exact start_powers h

end LogRank.PPT.Sites

#print axioms LogRank.PPT.Sites.lift_test
#print axioms LogRank.PPT.Sites.cut_score
#print axioms LogRank.PPT.Sites.initialize_marginal
#print axioms LogRank.PPT.Sites.attainable
#print axioms LogRank.PPT.Sites.scores

