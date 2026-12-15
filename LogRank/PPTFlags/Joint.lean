module
public import LogRank.PPTFlags.Basic
public import LogRank.PPTSites.Hull

/-!
# The linear removal map on a joint system

The partial transpose on the second block can destroy positivity for
an entangled input. We use the joint operation on the separable set,
where each product term is sent to a product of states.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Flags
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C S I J K : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype S] [Fintype I] [Fintype J] [Fintype K]

def removeJoint : Mat (A × Site B) →ₗ[ℝ] Mat (A × B) where
  toFun M := Matrix.of fun i j =>
    M (i.1,i.2,false) (j.1,j.2,false) + M (i.1,j.2,true) (j.1,i.2,true)
  map_add' M N := by ext i j; simp only [of_apply,Matrix.add_apply]; abel
  map_smul' t M := by ext i j; simp [smul_add]

omit [Fintype A] [Fintype B] in
lemma removeJoint_apply (M : Mat (A × Site B)) (i j : A × B) :
    removeJoint M i j =
      M (i.1,i.2,false) (j.1,j.2,false) + M (i.1,j.2,true) (j.1,i.2,true) := rfl

omit [Fintype A] [Fintype B] in
lemma remove_product (M : Mat A) (N : Mat (Site B)) :
    removeJoint (M ⊗ₖ N) = M ⊗ₖ remove N := by
  ext i j
  simp only [removeJoint_apply,kroneckerMap_apply,remove_apply,mul_add]

lemma remove_separable {M : Mat (A × Site B)}
    (h : M ∈ convexHull ℝ (Set.range fun p : State A × State (Site B) => p.1.A ⊗ₖ p.2.A)) :
    removeJoint M ∈ convexHull ℝ (Set.range fun p : State A × State B => p.1.A ⊗ₖ p.2.A) := by
  refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage removeJoint) h
  rintro _ ⟨⟨α,β⟩,rfl⟩
  exact subset_convexHull ℝ _ ⟨(α,remove_state β),(remove_product α.A β.A).symm⟩

lemma remove_density {M : Mat (A × Site B)}
    (h : M ∈ convexHull ℝ (Set.range fun p : State A × State (Site B) => p.1.A ⊗ₖ p.2.A)) :
    removeJoint M ∈ densities (A × B) := by
  refine convexHull_min ?_ (densities_convex _) (remove_separable h)
  rintro _ ⟨⟨α,β⟩,rfl⟩
  exact (α.tensor β).mem

omit [Fintype A] in
lemma remove_left (M : Mat (A × Site B)) :
    reduce (Equiv.refl (A × B)) (removeJoint M) = reduce (Equiv.refl _) M := by
  ext i j
  simp only [reduce_apply,Equiv.refl_apply,removeJoint_apply,Fintype.sum_prod_type,
    Fintype.sum_bool]
  exact sum_congr rfl fun _ _ => add_comm _ _

omit [Fintype B] in
lemma remove_right (M : Mat (A × Site B)) :
    reduce (Equiv.prodComm B A) (removeJoint M) = remove (reduce (Equiv.prodComm _ _) M) := by
  ext i j
  simp only [remove_apply,reduce_apply,Equiv.prodComm_apply,removeJoint_apply,sum_add_distrib]
  rfl

lemma remove_trace_joint (M : Mat (A × Site B)) :
    (removeJoint M).trace = M.trace := by
  simp only [trace,diag_apply,removeJoint_apply,Fintype.sum_prod_type,Fintype.sum_bool]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => add_comm _ _


def attach (k : K) (x : A × B) : A × B × K := (x.1,x.2,k)

lemma tagged_trace (T : K → Mat (A × B)) (M : Mat (A × B × K)) :
    (tagged T * M).trace = ∑ k, (T k * M.submatrix (attach k) (attach k)).trace := by
  let e := (pullTag A B K).symm
  rw [← trace_reorder e,← submatrix_mul_equiv _ _ e e e]
  have he : (tagged T).submatrix e e = blocks T := by
    ext x y
    rfl
  rw [he]
  simp only [trace,diag_apply,Matrix.mul_apply,blocks,of_apply,Fintype.sum_prod_type,
    ite_mul,zero_mul,← Finset.ite_sum_zero,Finset.sum_ite_eq,mem_univ,ite_true]
  rfl

lemma pt_pairing (T M : Mat (A × B)) :
    (T * pt M).trace = (pt T * M).trace := by
  let e : (A × B) × (A × B) ≃ (A × B) × (A × B) :=
    ⟨fun x => ((x.1.1,x.2.2),(x.2.1,x.1.2)),
     fun x => ((x.1.1,x.2.2),(x.2.1,x.1.2)),fun _ => rfl,fun _ => rfl⟩
  have h := e.sum_comp (fun x => pt T x.1 x.2 * M x.2 x.1)
  simp only [Fintype.sum_prod_type (α₁:=A × B) (α₂:=A × B)] at h
  exact h

lemma remove_pairing (T : Mat (A × B)) (M : Mat (A × Site B)) :
    (T * removeJoint M).trace = (lift T * M).trace := by
  have he : removeJoint M = M.submatrix (attach false) (attach false) +
      pt (M.submatrix (attach true) (attach true)) := rfl
  rw [he,Matrix.mul_add,trace_add,pt_pairing,lift,tagged_trace,Fintype.sum_bool]
  exact add_comm _ _

lemma remove_score (T : Mat (A × B)) (M : Mat (A × Site B)) :
    Mirror.readout T (removeJoint M) = Mirror.readout (lift T) M :=
  congrArg Complex.re (remove_pairing T M)

lemma remove_product_score (T : Mat (A × B)) (α : State A) (β : State (Site B)) :
    score T α (remove_state β) = score (lift T) α β := by
  simpa only [remove_product,score,Mirror.readout,remove_state] using remove_score T (α.A ⊗ₖ β.A)

end LogRank.PPT.Flags
