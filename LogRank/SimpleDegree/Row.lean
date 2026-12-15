module
public import LogRank.SimpleDegree.Probe
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-! Row transvections and the action of a variable column. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {n F ι : Type} [Fintype n] [DecidableEq n] [Field F] [Fintype ι] [DecidableEq ι]

open Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable {i j k : n}

def generators (F : Type) [Field F] (i : n) : Set (Matrix.SpecialLinearGroup n F) :=
  {g | ∃ j, ∃ hij : i ≠ j, ∃ c : F, g = transvection hij c}

def row (F : Type) [Field F] (i : n) : Subgroup (Matrix.SpecialLinearGroup n F) :=
  Subgroup.closure (generators F i)

lemma row_mem (hij : i ≠ j) (c : F) : transvection hij c ∈ row F i :=
  Subgroup.subset_closure ⟨j,hij,c,rfl⟩

instance row_comm (F : Type) [Field F] (i : n) : IsMulCommutative (row F i) := by
  apply Subgroup.isMulCommutative_closure
  rintro _ ⟨j,hij,c,rfl⟩ _ ⟨k,hik,d,rfl⟩ _
  apply Subtype.ext
  change (↑(transvection hij c * transvection hik d) : Matrix n n F) =
    ↑(transvection hik d * transvection hij c)
  simp only [Matrix.SpecialLinearGroup.coe_mul,transvection_coe,Matrix.mul_add,Matrix.add_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hik.symm]
  abel

def column (j : n) (w : n → F) (hw : w j = 1) : Matrix.SpecialLinearGroup n F :=
  ⟨(1 : Matrix n n F).updateCol j w,by
    have h := Matrix.det_updateCol_sum (1 : Matrix n n F) j w
    simpa [Matrix.one_apply,hw] using h⟩

lemma column_move (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (w : n → F) (hw : w j = 1) (t : F) :
    transvection hik t * column j w hw =
      column j w hw * (transvection hik t * transvection hij (t * w k)) := by
  rw [← mul_assoc]
  apply Subtype.ext
  let A := (1 : Matrix n n F).updateCol j w
  change (1 + Matrix.single i k t) * A =
    (A * (1 + Matrix.single i k t)) * (1 + Matrix.single i j (t*w k))
  unfold A
  ext a b
  by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases hk : b = k <;>
    simp_all [Matrix.add_mul, Matrix.mul_add, Matrix.one_apply, Ne.symm hkj]
  grind

end LogRank.SimpleDegree
