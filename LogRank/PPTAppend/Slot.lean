module
public import LogRank.PPTAppend.Image

/-!
# Appending a label-dependent message by orthogonal factor columns
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset Real
open Reflection
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I K J : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq X] [DecidableEq I] [DecidableEq K]

/-- The outcome is a row index, the new block coordinate a column index.
The previous label and block coordinate are unchanged. -/
def slot (ρ : X → State I) (K : Type) [DecidableEq K] (i : I) :
    Matrix (X × I × K) (X × K) ℂ :=
  of fun z a => if (z.1,z.2.2) = a then (ρ z.1).factor i z.2.1 else 0

def label (K : Type) [DecidableEq K] (f : X → ℂ) : Mat (X × K) :=
  diagonal fun z => f z.1

lemma label_slot (ρ : X → State I) (i : I) (f : X → ℂ) :
    label (I × K) f * slot ρ K i = slot ρ K i * label K f := by
  ext ⟨x,j,k⟩ ⟨y,l⟩ : 1
  rw [label,label,diagonal_mul,mul_diagonal,slot,of_apply]
  by_cases h : (x,k) = (y,l)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact mul_comm _ _
  simp [h]

omit [DecidableEq X] [DecidableEq I] [DecidableEq K] in
lemma row_sum (f : X × I × K → ℂ) :
    ∑ z, f z = ∑ i, ∑ z : X × K, f (z.1,i,z.2) := by
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]

lemma slot_gram (ρ : X → State I) (i j : I) :
    (slot ρ K i)ᴴ * slot ρ K j = label K (fun x => (ρ x).A j i) := by
  ext ⟨x,k⟩ ⟨y,l⟩ : 1
  rw [Matrix.mul_apply,row_sum]
  simp only [slot,conjTranspose_apply,of_apply,Complex.star_def,Prod.mk.eta,
    apply_ite (conj : ℂ → ℂ),map_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  rw [label,diagonal_apply]
  by_cases h : (x,k) = (y,l)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simpa using (ρ x).factor_rows i j
  simp only [h,↓reduceIte,mul_zero,Finset.sum_const_zero]

lemma slot_iso (ρ : X → State I) :
    ∑ i, (slot ρ K i)ᴴ * slot ρ K i = 1 := by
  ext a b : 1
  simp only [Matrix.sum_apply,slot_gram,label,diagonal_apply,Matrix.one_apply]
  by_cases h : a = b
  · subst b
    simp only [↓reduceIte]
    exact (ρ a.1).tr
  simp [h]

omit [Fintype J] in
lemma slot_mul (ρ : X → State I) (i : I) (A : Matrix (X × K) J ℂ)
    (x : X) (j : I) (k : K) (l : J) :
    (slot ρ K i * A) (x,j,k) l = (ρ x).factor i j * A (x,k) l := by
  simp [Matrix.mul_apply,slot]

omit [Fintype J] in
lemma mul_slot_adj (ρ : X → State I) (i : I) (A : Matrix J (X × K) ℂ)
    (x : X) (j : I) (k : K) (l : J) :
    (A * (slot ρ K i)ᴴ) l (x,j,k) = A l (x,k) * conj ((ρ x).factor i j) := by
  simp [Matrix.mul_apply,slot,apply_ite (star : ℂ → ℂ)]

end LogRank.PPT.Block

