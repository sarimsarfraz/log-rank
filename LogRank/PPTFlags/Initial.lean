module
public import LogRank.PPTFlags.Pad

/-! Initializing a single flag at zero costs nothing in score. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Flags
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C S I J K : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype S] [Fintype I] [Fintype J] [Fintype K]

def start (M : Mat B) : Mat (Site B) :=
  Matrix.of fun i j => if i.2 = false ∧ j.2 = false then M i.1 j.1 else 0

def start_state (β : State B) : State (Site B) :=
  pad β (Equiv.refl _) false

lemma start_state_A (β : State B) : (start_state β).A = start β.A :=
  Matrix.ext fun i j => pad_apply _ _ _ i j

omit [Fintype B] in
lemma start_inverse (M : Mat B) : remove (start M) = M := by
  ext i j
  simp [remove_apply,start]

def startJoint : Mat (A × B) →ₗ[ℝ] Mat (A × Site B) where
  toFun M := Matrix.of fun i j =>
    if i.2.2 = false ∧ j.2.2 = false then M (i.1,i.2.1) (j.1,j.2.1) else 0
  map_add' M N := by
    ext x y
    simp only [of_apply,Matrix.add_apply]
    split <;> simp
  map_smul' t M := by
    ext x y
    simp only [of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

omit [Fintype A] [Fintype B] in
lemma startJoint_apply (M : Mat (A × B)) (i j : A × Site B) :
    startJoint M i j =
      if i.2.2 = false ∧ j.2.2 = false then M (i.1,i.2.1) (j.1,j.2.1) else 0 := rfl

omit [Fintype A] [Fintype B] in
lemma start_product (M : Mat A) (N : Mat B) :
    startJoint (M ⊗ₖ N) = M ⊗ₖ start N := by
  ext i j
  simp only [startJoint_apply,start,of_apply,kroneckerMap_apply,mul_ite,mul_zero]

omit [Fintype A] [Fintype B] in
lemma startJoint_inverse (M : Mat (A × B)) : removeJoint (startJoint M) = M := by
  ext i j
  simp [removeJoint_apply,startJoint_apply]

lemma start_separable {M : Mat (A × B)}
    (h : M ∈ convexHull ℝ (Set.range fun p : State A × State B => p.1.A ⊗ₖ p.2.A)) :
    startJoint M ∈ convexHull ℝ (Set.range fun p : State A × State (Site B) => p.1.A ⊗ₖ p.2.A) := by
  refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage startJoint) h
  rintro _ ⟨⟨α,β⟩,rfl⟩
  refine subset_convexHull ℝ _ ⟨(α,start_state β),?_⟩
  exact (congrArg (fun N => α.A ⊗ₖ N) (start_state_A β)).trans (start_product _ _).symm

def initial (G : State (A × B)) : State (A × Site B) :=
  pad G (Equiv.prodAssoc A B Bool).symm false

lemma initial_A (G : State (A × B)) : (initial G).A = startJoint G.A :=
  Matrix.ext fun i j => pad_apply _ _ _ i j

lemma initial_inverse (G : State (A × B)) : removeJoint (initial G).A = G.A :=
  (congrArg removeJoint (initial_A G)).trans (startJoint_inverse _)

lemma initial_score (T : Mat (A × B)) (G : State (A × B)) :
    Mirror.readout (lift T) (initial G).A = Mirror.readout T G.A := by
  rw [← remove_score,initial_inverse]

lemma initial_left (G : State (A × B)) : (initial G).leftMarg = G.leftMarg := by
  have h := remove_left (initial G).A
  rw [initial_inverse] at h
  exact State.ext h.symm

lemma initial_right (G : State (A × B)) : (initial G).rightMarg = start_state G.rightMarg := by
  apply State.ext
  ext i j
  rw [start_state_A]
  simp only [State.rightMarg_apply,initial_A,startJoint_apply,start,of_apply]
  by_cases h : i.2 = false ∧ j.2 = false <;> simp [h]

lemma initial_remove_right (G : State (A × B)) :
    remove (initial G).rightMarg.A = G.rightMarg.A := by
  rw [initial_right,start_state_A,start_inverse]

end LogRank.PPT.Flags

