module
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.FieldTheory.Finite.Basic

/-! Sparse sums of matrix units and a kernel-reduced equality check in characteristic two. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Ree
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


abbrev I := Fin 26
abbrev R := Fin 8
abbrev Entry := I × I
abbrev Rows := List Entry
abbrev Mat (F : Type) := Matrix I I F

namespace Sparse

def prodOne (p q : Entry) : Rows :=
  if p.2 = q.1 then [(p.1,q.2)] else []

def prod (s t : Rows) : Rows := s.flatMap fun p => t.flatMap (prodOne p)

def toggle (p : Entry) (s : Rows) : Rows := if p ∈ s then s.erase p else p :: s

def reduced (s : Rows) : Rows := s.foldr toggle []

def vanishes (s : Rows) : Bool := (reduced s).isEmpty

variable (F : Type) [Field F]

def eval (s : Rows) : Mat F :=
  (s.map fun p => Matrix.single p.1 p.2 (1:F)).sum

@[simp] lemma eval_nil : eval F [] = 0 := rfl

@[simp] lemma eval_cons (p : Entry) (s : Rows) :
    eval F (p :: s) = Matrix.single p.1 p.2 1 + eval F s := by
  simp [eval]

@[simp] lemma eval_append (s t : Rows) :
    eval F (s ++ t) = eval F s + eval F t := by
  simp [eval]

lemma eval_prodOne (p q : Entry) :
    eval F (prodOne p q) = Matrix.single p.1 p.2 1 * Matrix.single q.1 q.2 1 := by
  by_cases h : p.2 = q.1
  · simp [prodOne,h,Matrix.single_mul_single_same]
  simp [prodOne,h,Matrix.single_mul_single_of_ne _ _ _ _ h]

lemma eval_prodLeft (p : Entry) (t : Rows) :
    eval F (t.flatMap (prodOne p)) = Matrix.single p.1 p.2 1 * eval F t := by
  induction t with
  | nil => simp
  | cons q t ih =>
    rw [List.flatMap_cons,eval_append,eval_prodOne,ih,eval_cons,mul_add]

@[simp] lemma eval_prod (s t : Rows) :
    eval F (prod s t) = eval F s * eval F t := by
  unfold prod
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [List.flatMap_cons,eval_append,eval_prodLeft,ih,eval_cons,add_mul]

variable [CharP F 2]

lemma twice (A : Mat F) : A + A = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (A i j)

lemma eval_toggle (p : Entry) (s : Rows) :
    eval F (toggle p s) = Matrix.single p.1 p.2 1 + eval F s := by
  by_cases h : p ∈ s
  · have he : eval F s = eval F (p :: s.erase p) :=
      ((List.perm_cons_erase h).map _).sum_eq
    rw [toggle,ite_eq_left h,he,eval_cons,← add_assoc,twice F,zero_add]
  simp [toggle,h]

lemma eval_reduced (s : Rows) : eval F (reduced s) = eval F s := by
  unfold reduced
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [List.foldr_cons,eval_toggle,ih,eval_cons]

lemma checked_zero {s : Rows} (h : vanishes s = true) : eval F s = 0 := by
  rw [← eval_reduced]
  unfold vanishes at h
  rw [List.isEmpty_iff.mp h,eval_nil]

lemma checked_eq {s t : Rows} (h : vanishes (s ++ t) = true) :
    eval F s = eval F t := by
  have he := checked_zero F h
  rw [eval_append] at he
  apply add_right_cancel (b := eval F t)
  rw [he,twice F]

end Sparse
end LogRank.Exceptional.Ree
