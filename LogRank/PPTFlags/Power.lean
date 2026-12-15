module
public import LogRank.PPTFlags.Remove
public import LogRank.PPTFlags.Initial
public import LogRank.PPTSites.Tensor

/-! The product hull with identical factors in each group. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X A I J : Type} {B S R : X → Type}

def start : Mat (System A B S) →ₗ[ℝ] Mat (System A (Flagged B) S) where
  toFun M := Matrix.of fun x y =>
    if bits x = blank S ∧ bits y = blank S then M (data x) (data y) else 0
  map_add' M N := by
    ext x y
    simp only [of_apply,Matrix.add_apply]
    split <;> simp
  map_smul' t M := by
    ext x y
    simp only [of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

lemma start_apply (M : Mat (System A B S)) (x y : System A (Flagged B) S) :
    start M x y =
      if bits x = blank S ∧ bits y = blank S then M (data x) (data y) else 0 := rfl

variable [Fintype A] [Fintype I] [Fintype J] [Fintype X] [DecidableEq X]
  [∀ j, Fintype (B j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

omit [Fintype A] [∀ j, Fintype (B j)] in
lemma remove_start (M : Mat (System A B S)) : remove (start M) = M := by
  ext x y
  simp only [remove_apply,start_apply,bits_put,and_self,data_put]
  rw [sum_ite_eq',ite_eq_left (mem_univ _),mix_blank,mix_blank]

lemma remove_power (S : X → Type) [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    (α : State A) (β : ∀ j, State (Flags.Site (B j))) :
    remove (power S α β) = power S α (fun j => Flags.remove_state (β j)) := by
  ext x y
  have h (j : X) (s : S j) : (Flags.remove_state (β j)).A (x.2 j s) (y.2 j s) =
      ∑ b : Bool, (β j).A ((if b then y.2 j s else x.2 j s),b)
        ((if b then x.2 j s else y.2 j s),b) := by
    rw [Fintype.sum_bool]
    exact add_comm _ _
  simp only [power,remove_apply,of_apply,h,Fintype.prod_sum,Finset.mul_sum]
  rfl

lemma remove_powers {M : Mat (System A (Flagged B) S)}
    (h : M ∈ convexHull ℝ (powers A (Flagged B) S)) :
    remove M ∈ convexHull ℝ (powers A B S) := by
  refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage remove) h
  rintro _ ⟨⟨α,β⟩,rfl⟩
  exact subset_convexHull ℝ _ ⟨(α,fun j => Flags.remove_state (β j)),
    (remove_power S α β).symm⟩

omit [DecidableEq X] [∀ j, DecidableEq (S j)] in
lemma product_blank (z w : Mask S) (f : ∀ j, S j → ℂ) :
    (∏ j, ∏ s, if z j s = false ∧ w j s = false then f j s else 0) =
    if z = blank S ∧ w = blank S then ∏ j, ∏ s, f j s else 0 := by
  by_cases h : z = blank S ∧ w = blank S
  · obtain ⟨rfl,rfl⟩ := h
    simp [blank]
  rw [ite_eq_right h]
  have hh : ¬ ∀ j, ∀ s : S j, z j s = false ∧ w j s = false := by
    intro h'
    exact h ⟨funext fun j => funext fun s => (h' j s).1,
      funext fun j => funext fun s => (h' j s).2⟩
  obtain ⟨j,hj⟩ := not_forall.mp hh
  obtain ⟨s,hs⟩ := not_forall.mp hj
  exact prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ s) (ite_eq_right hs))

omit [DecidableEq X] [∀ j, DecidableEq (S j)] in
lemma start_power (S : X → Type) [∀ j, Fintype (S j)]
    (α : State A) (β : ∀ j, State (B j)) :
    start (power S α β) = power S α (fun j => Flags.start_state (β j)) := by
  ext x y
  simp only [start_apply,power,of_apply,Flags.start_state_A,Flags.start]
  have h := product_blank (bits x) (bits y)
    (fun j s => (β j).A (x.2 j s).1 (y.2 j s).1)
  rw [show (bits x) = (fun j s => (x.2 j s).2) from rfl,
    show (bits y) = (fun j s => (y.2 j s).2) from rfl] at h ⊢
  rw [h,mul_ite,mul_zero]
  split <;> rfl

omit [DecidableEq X] [∀ j, DecidableEq (S j)] in
lemma start_powers {M : Mat (System A B S)}
    (h : M ∈ convexHull ℝ (powers A B S)) :
    start M ∈ convexHull ℝ (powers A (Flagged B) S) := by
  refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage start) h
  rintro _ ⟨⟨α,β⟩,rfl⟩
  exact subset_convexHull ℝ _ ⟨(α,fun j => Flags.start_state (β j)),
    (start_power S α β).symm⟩

lemma scores (T : Mat (System A B S)) :
    Mirror.readout (lift T) '' convexHull ℝ (powers A (Flagged B) S) =
      Mirror.readout T '' convexHull ℝ (powers A B S) := by
  ext r
  constructor
  · rintro ⟨M,h,rfl⟩
    exact ⟨remove M,remove_powers h,remove_score _ _⟩
  · rintro ⟨M,h,rfl⟩
    refine ⟨start M,start_powers h,?_⟩
    rw [← remove_score,remove_start]

end LogRank.PPT.Sites

