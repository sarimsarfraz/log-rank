module
public import LogRank.SimpleDegree.Exceptional.Ree.Generators
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

/-! Conjugation identities on two orthogonal rank-one subgroups. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Ree
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F] [CharP F 2]


open Sparse

/-- Positive and negative simple roots from the two ends of the diagram. -/
inductive Outside : R → R → Prop
  | left : Outside 0 4
  | right : Outside 3 7

/-- Coefficients of the four nonconstant terms of
\((1+tP+t^2Q)M(1+tP+t^2Q)\). -/
def cOne (i : R) (M : Rows) := prod (first i) M ++ prod M (first i)

def cTwo (i : R) (M : Rows) :=
  prod (second i) M ++ prod (prod (first i) M) (first i) ++ prod M (second i)

def cThree (i : R) (M : Rows) :=
  prod (prod (second i) M) (first i) ++ prod (prod (first i) M) (second i)

def cFour (i : R) (M : Rows) := prod (prod (second i) M) (second i)

omit [CharP F 2] in
lemma expand_conj (i : R) (M : Rows) (t : F) :
    step i t * eval F M * step i t =
      eval F M + t • eval F (cOne i M) + t^2 • eval F (cTwo i M) +
        t^3 • eval F (cThree i M) + t^4 • eval F (cFour i M) := by
  have h31 : t*t^2 = t^3 := (pow_succ' t 2).symm
  have h32 : t^2*t = t^3 := (pow_succ t 2).symm
  have h4 : t^2*t^2 = t^4 := (pow_add t 2 2).symm
  simp only [step,cOne,cTwo,cThree,cFour,eval_append,eval_prod,mul_assoc,add_mul,mul_add,
    mul_one,one_mul,smul_add,smul_mul_assoc,mul_smul_comm,smul_smul,← sq t,h31,h32,h4]
  abel

def stringOne (i j : R) : Bool :=
  vanishes (cOne i (first j) ++ cOne j (first i)) &&
  vanishes (cTwo i (first j) ++ first i) &&
  vanishes (cTwo j (first i) ++ first j) &&
  vanishes (cThree i (first j)) && vanishes (cFour i (first j)) &&
  vanishes (cThree j (first i)) && vanishes (cFour j (first i))

def stringTwo (i j : R) : Bool :=
  vanishes (cOne i (second j) ++ cThree j (second i)) &&
  vanishes (cTwo i (second j) ++ cTwo j (second i)) &&
  vanishes (cThree i (second j) ++ cOne j (second i)) &&
  vanishes (cFour i (second j) ++ second i) &&
  vanishes (cFour j (second i) ++ second j)

variable {i j : R}

lemma reverse_one (ho : Outside i j) {c : F} (hc : c ≠ 0) :
    step i c * eval F (first j) * step i c =
    c^2 • (step j c⁻¹ * eval F (first i) * step j c⁻¹) := by
  have h : stringOne i j = true := by cases ho <;> decide
  simp only [stringOne,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := h
  rw [expand_conj,expand_conj,checked_eq F h₁,checked_eq F h₂,checked_eq F h₃,
    checked_zero F h₄,checked_zero F h₅,checked_zero F h₆,checked_zero F h₇]
  simp only [smul_zero,add_zero]
  match_scalars <;> field_simp

lemma reverse_two (ho : Outside i j) {c : F} (hc : c ≠ 0) :
    step i c * eval F (second j) * step i c =
    c^4 • (step j c⁻¹ * eval F (second i) * step j c⁻¹) := by
  have h : stringTwo i j = true := by cases ho <;> decide
  simp only [stringTwo,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  rw [expand_conj,expand_conj,checked_eq F h₁,checked_eq F h₂,checked_eq F h₃,
    checked_eq F h₄,checked_eq F h₅]
  match_scalars <;> field_simp

lemma param_conj (i j : R) (c t : F) :
    step i c * step j t * step i c = 1 +
      t • (step i c * eval F (first j) * step i c) +
      t^2 • (step i c * eval F (second j) * step i c) := by
  rw [step.eq_def j t,mul_add,mul_add,mul_one,mul_smul_comm,mul_smul_comm,
    add_mul,add_mul,step_self,smul_mul_assoc,smul_mul_assoc]

lemma rank_one (ho : Outside i j) {c : F} (hc : c ≠ 0) (t : F) :
    root i c * root j t * root i c =
    root j c⁻¹ * root i (c^2*t) * root j c⁻¹ := by
  apply Units.ext
  change step i c * step j t * step i c =
    step j c⁻¹ * step i (c^2*t) * step j c⁻¹
  rw [param_conj,param_conj,reverse_one ho hc,reverse_two ho hc,smul_smul,smul_smul,
    mul_comm t,mul_pow,← pow_mul,mul_comm (t^2)]

end LogRank.Exceptional.Ree
