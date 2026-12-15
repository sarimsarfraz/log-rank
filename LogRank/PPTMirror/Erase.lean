module
public import LogRank.PPTMirror.Spec
public import LogRank.PPTSites.Density
public import LogRank.PPTReflection.Main

/-! Erasing a coordinate by rectangular Kraus matrices. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Reflection

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

/-- Each erasure is a coordinate restriction. -/
def erase (e : I × K ≃ X) (i : I) : Matrix K X ℂ :=
  Matrix.of fun k x => if e (i,k) = x then 1 else 0

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] [DecidableEq L] [Fintype L] in
lemma erase_left (e : I × K ≃ X) (i : I) (M : Matrix X L ℂ) (k : K) (l : L) :
    (erase e i * M) k l = M (e (i,k)) l := by
  simp [Matrix.mul_apply,erase,ite_mul]

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] [DecidableEq L] [Fintype L] in
lemma erase_right (e : I × K ≃ X) (i : I) (M : Matrix L X ℂ) (l : L) (k : K) :
    (M * (erase e i)ᴴ) l k = M l (e (i,k)) := by
  simp [Matrix.mul_apply,erase,mul_ite]

omit [DecidableEq I] [DecidableEq K] in
lemma erase_iso (e : I × K ≃ X) : ∑ i, (erase e i)ᴴ * erase e i = 1 := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,erase,of_apply]
  rw [← Fintype.sum_prod_type' (fun i k => star (if e (i,k) = x then (1:ℂ) else 0) *
    (if e (i,k) = y then 1 else 0))]
  rw [Equiv.sum_comp e (fun a => star (if a = x then (1:ℂ) else 0) *
    (if a = y then 1 else 0))]
  simp [Matrix.one_apply,eq_comm]

omit [DecidableEq I] [DecidableEq K] in
lemma erase_push (e : I × K ≃ X) (G : State X) :
    (∑ i, erase e i * G.A * (erase e i)ᴴ) = (G.pull e).rightMarg.A := by
  ext x y
  simp only [Matrix.sum_apply,erase_right,erase_left,State.rightMarg_apply,State.pull_apply]
omit [DecidableEq I] [DecidableEq K] in
theorem channel {G : State X} (hg : G.A.PosDef) (e : I × K ≃ X) :
    Channel G (G.pull e).rightMarg (erase e) :=
  ⟨hg,State.rightMarg_posDef (State.pull_posDef hg e),erase_iso e,erase_push e G⟩

end LogRank.PPT.Mirror
