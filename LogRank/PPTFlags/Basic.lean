module
public import LogRank.PPTMirror.Spec
public import LogRank.PPTSites.Reduction
public import LogRank.PPTMessage.Tagged
public import LogRank.PPTHilbert.Transpose

/-!
# A classical flag for partial transpose

On a single flagged register the two diagonal blocks are added after
transposing the second one. The result is a state whenever the input is
a state. Switching the bit on a transposed copy leaves it unchanged.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Flags
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C S I J K : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype S] [Fintype I] [Fintype J] [Fintype K]

abbrev Site (B : Type) := B × Bool

def flip (B : Type) : Equiv.Perm (Site B) where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv x := by simp
  right_inv x := by simp

omit [Fintype B] in
lemma flip_flip (x : Site B) : flip B (flip B x) = x := by simp [flip]

def remove : Mat (Site B) →ₗ[ℝ] Mat B where
  toFun M := Matrix.of fun i j => M (i,false) (j,false) + M (j,true) (i,true)
  map_add' M N := by ext i j; simp only [of_apply,Matrix.add_apply]; abel
  map_smul' t M := by ext i j; simp [smul_add]

omit [Fintype B] in
lemma remove_apply (M : Mat (Site B)) (i j : B) :
    remove M i j = M (i,false) (j,false) + M (j,true) (i,true) := rfl

omit [Fintype B] in
lemma remove_transpose_flip (M : Mat (Site B)) :
    remove (Mᵀ.submatrix (flip B) (flip B)) = remove M := by
  ext i j
  exact add_comm _ _

omit [Fintype B] in
lemma remove_psd {M : Mat (Site B)} (h : M.PosSemidef) : (remove M).PosSemidef :=
  (h.submatrix (fun i => (i,false))).add (h.submatrix (fun i => (i,true))).transpose

lemma remove_trace (M : Mat (Site B)) : (remove M).trace = M.trace := by
  simp only [trace,diag_apply,remove_apply,Fintype.sum_prod_type,Fintype.sum_bool]
  exact sum_congr rfl fun _ _ => add_comm _ _

def remove_state (G : State (Site B)) : State B where
  A := remove G.A
  psd := remove_psd G.psd
  tr := (remove_trace G.A).trans G.tr

/-- The flag controls whether to transpose the second register. -/
def lift (T : Mat (A × B)) : Mat (A × Site B) :=
  tagged (fun i : Bool => if i then pt T else T)

omit [Fintype A] [Fintype B] in
lemma lift_apply (T : Mat (A × B)) (i j : A) (u v : B) (z w : Bool) :
    lift T (i,u,z) (j,v,w) =
      if z = w then (if z then T (i,v) (j,u) else T (i,u) (j,v)) else 0 := by
  cases z <;> cases w <;> simp [lift,tagged,blocks,pullTag,pt]

lemma lift_test {T : Mat (A × B)} (h : Test T) : Test (lift T) := by
  refine tagged_test (fun z => ?_)
  cases z
  · exact h
  · exact ⟨herm_pt h.1,h.2.2,h.2.1⟩

omit [Fintype A] [Fintype B] in
lemma pt_lift (T : Mat (A × B)) :
    pt (lift T) = (lift T).submatrix (Equiv.prodCongr (Equiv.refl A) (flip B))
      (Equiv.prodCongr (Equiv.refl A) (flip B)) := by
  ext ⟨i,u,z⟩ ⟨j,v,w⟩
  cases z <;> cases w <;> simp [lift,tagged,blocks,pullTag,pt,flip]

lemma flip_score (T : Mat (A × B)) (M : Mat (A × Site B)) :
    Mirror.readout (lift T) (M.submatrix (Equiv.prodCongr (Equiv.refl A) (flip B))
      (Equiv.prodCongr (Equiv.refl A) (flip B))) = Mirror.readout (pt (lift T)) M := by
  let e := Equiv.prodCongr (Equiv.refl A) (flip B)
  unfold Mirror.readout
  rw [pt_lift,← trace_reorder e (lift T * _)]
  have h : (M.submatrix e e).submatrix e e = M := by
    ext i j
    change M (i.1,flip B (flip B i.2)) (j.1,flip B (flip B j.2)) = M i j
    rw [flip_flip,flip_flip]
  rw [← submatrix_mul_equiv _ _ e e,h]

end LogRank.PPT.Flags

