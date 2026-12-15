module
public import LogRank.PPTFlags.Initialize

/-!
# The same attainable separable scores with or without flags

The equality holds even after fixing the first marginal and the
result of removing the flag on the second marginal.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Flags
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C S I J K : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype S] [Fintype I] [Fintype J] [Fintype K]

def separable (A B : Type) [Fintype A] [Fintype B] : Set (Mat (A × B)) :=
  convexHull ℝ (Set.range (fun p : State A × State B => p.1.A ⊗ₖ p.2.A))

def removeJoint_state (G : State (A × Site B)) (h : G.A ∈ separable A (Site B)) :
    State (A × B) where
  A := removeJoint G.A
  psd := (remove_density h).1
  tr := (remove_density h).2

lemma removeJoint_left (G : State (A × Site B)) (h : G.A ∈ separable A (Site B)) :
    (removeJoint_state G h).leftMarg = G.leftMarg :=
  State.ext (remove_left G.A)

lemma removeJoint_right (G : State (A × Site B)) (h : G.A ∈ separable A (Site B)) :
    (removeJoint_state G h).rightMarg = remove_state G.rightMarg :=
  State.ext (remove_right G.A)

lemma attainable (T : Mat (A × B)) (α : State A) (β : State B) (r : ℝ) :
    (∃ G : State (A × Site B), G.A ∈ separable A (Site B) ∧ G.leftMarg = α ∧
      remove_state G.rightMarg = β ∧ Mirror.readout (lift T) G.A = r) ↔
    ∃ G : State (A × B), G.A ∈ separable A B ∧ G.leftMarg = α ∧
      G.rightMarg = β ∧ Mirror.readout T G.A = r := by
  constructor
  · rintro ⟨G,h,hα,hβ,he⟩
    exact ⟨removeJoint_state G h,remove_separable h,(removeJoint_left G h).trans hα,
      (removeJoint_right G h).trans hβ,(remove_score _ _).trans he⟩
  · rintro ⟨G,h,hα,hβ,he⟩
    refine ⟨initial G,?_,(initial_left G).trans hα,
      (State.ext (initial_remove_right G)).trans hβ,(initial_score _ _).trans he⟩
    rw [initial_A]
    exact start_separable h

lemma scores (T : Mat (A × B)) :
    Mirror.readout (lift T) '' separable A (Site B) = Mirror.readout T '' separable A B := by
  ext r
  constructor
  · rintro ⟨M,h,rfl⟩
    exact ⟨removeJoint M,remove_separable h,remove_score _ _⟩
  · rintro ⟨M,h,rfl⟩
    refine ⟨startJoint M,start_separable h,?_⟩
    rw [← remove_score,startJoint_inverse]

end LogRank.PPT.Flags

#print axioms LogRank.PPT.Flags.lift_test
#print axioms LogRank.PPT.Flags.initialize_one
#print axioms LogRank.PPT.Flags.attainable
#print axioms LogRank.PPT.Flags.scores

