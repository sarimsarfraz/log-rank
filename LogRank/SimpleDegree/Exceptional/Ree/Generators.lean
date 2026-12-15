module
public import LogRank.SimpleDegree.Exceptional.Ree.Sparse

/-! The eight signed simple-root matrices of F₄ in the 26-dimensional representation. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Ree
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


open Sparse

/-- The order of the rows is A, B, C, D, -A, -B, -C, -D,
with A and B the two short simple roots. Entry numbers start at zero. -/
def first : R → Rows :=
  ![[(0,1),(5,7),(6,9),(8,11),(10,13),(12,14),(15,16),(17,18),(19,20),(24,25)],
    [(1,2),(3,5),(4,6),(8,10),(11,12),(13,15),(14,16),(18,21),(20,22),(23,24)],
    [(2,3),(6,8),(9,11),(15,17),(16,18),(22,23)],
    [(3,4),(5,6),(7,9),(17,19),(18,20),(21,22)],
    [(1,0),(7,5),(9,6),(11,8),(12,10),(14,13),(16,15),(18,17),(20,19),(25,24)],
    [(2,1),(5,3),(6,4),(10,8),(13,11),(15,12),(16,14),(21,18),(22,20),(24,23)],
    [(3,2),(8,6),(11,9),(17,15),(18,16),(23,22)],
    [(4,3),(6,5),(9,7),(19,17),(20,18),(22,21)]]

def second : R → Rows :=
  ![[(10,14)],
    [(11,15)],
    [],
    [],
    [(14,10)],
    [(15,11)],
    [],
    []]

def mate : R → R := ![3,2,1,0,7,6,5,4]

def short (i : R) : Bool := decide (i.val % 4 < 2)

@[simp] lemma mate_mate (i : R) : mate (mate i) = i := by fin_cases i <;> decide

lemma short_mate (i : R) : short (mate i) = !short i := by fin_cases i <;> decide

lemma zero_products (i : R) :
    prod (first i) (first i) = [] ∧ prod (first i) (second i) = [] ∧
    prod (second i) (first i) = [] ∧ prod (second i) (second i) = [] := by
  fin_cases i <;> decide

variable {F : Type} [Field F] [CharP F 2]

def step (i : R) (t : F) : Mat F :=
  1 + t • eval F (first i) + t^2 • eval F (second i)

lemma step_add (i : R) (s t : F) : step i (s+t) = step i s * step i t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := zero_products i
  simp only [step,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    ← eval_prod,h₁,h₂,h₃,h₄,eval_nil,smul_zero,add_zero,add_smul,
    CharTwo.add_sq]
  abel

omit [CharP F 2] in
lemma step_zero (i : R) : step i (0:F) = 1 := by simp [step]

lemma step_self (i : R) (t : F) : step i t * step i t = 1 := by
  rw [← step_add,CharTwo.add_self_eq_zero,step_zero]

def root (i : R) (t : F) : GL I F :=
  ⟨step i t,step i t,step_self i t,step_self i t⟩

@[simp] lemma root_val (i : R) (t : F) : (root i t).val = step i t := rfl

@[simp] lemma root_inv (i : R) (t : F) : (root i t)⁻¹ = root i t := rfl

lemma root_add (i : R) (s t : F) : root i (s+t) = root i s * root i t :=
  Units.ext (step_add i s t)

@[simp] lemma root_zero (i : R) : root i (0:F) = 1 := Units.ext (step_zero i)

/-- The ordinary matrix group before taking fixed points. -/
def four (F : Type) [Field F] [CharP F 2] : Subgroup (GL I F) :=
  closure {g | ∃ (i : R) (t : F), g = root i t}

lemma root_mem (i : R) (t : F) : root i t ∈ four F :=
  subset_closure ⟨i,t,rfl⟩

end LogRank.Exceptional.Ree
