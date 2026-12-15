module
public import LogRank.ScaleModel.Pin

/-! Separating the constant and first-order terms of a complex product. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {I Z V X : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype X]

def higher (I : Type) [Fintype I] [DecidableEq I] : Finset (Finset I) :=
  univ.filter fun s => 2 ≤ s.card

lemma sum_split_sets {M : Type} [AddCommMonoid M] (f : Finset I → M) :
    (∑ s : Finset I, f s) = f ∅ + (∑ i, f {i}) + ∑ s ∈ higher I, f s := by
  let A := (univ : Finset (Finset I)).filter (fun s => ¬2 ≤ s.card)
  have hA : A = insert ∅ (univ.image fun i => ({i} : Finset I)) := by
    ext s
    simp only [A,mem_filter,mem_univ,true_and,mem_insert,mem_image]
    conv => rhs; rhs; enter [1,a]; rw [eq_comm]
    rw [← card_eq_one,← card_eq_zero]
    omega
  have hu : (∑ s ∈ higher I, f s) + ∑ s ∈ A, f s = ∑ s, f s :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← hu,hA,sum_insert,sum_image singleton_injective.injOn,add_comm]
  simp

def centeredPart (m x : I → Z → ℂ) (s : Finset I) :=
  product (fun i => if i ∈ s then x i - m i else m i)

omit [Fintype Z] in
lemma centeredPart_empty (m x : I → Z → ℂ) :
    centeredPart m x ∅ = product m := by simp [centeredPart]

lemma centeredPart_singleton (m x : I → Z → ℂ) (i : I) :
    centeredPart m x {i} = pin m i *ᵥ (x i - m i) := by
  let w := fun j => if j ∈ ({i} : Finset I) then x j-m j else m j
  have h (j : I) (hj : j ≠ i) : m j = w j := by simp [w,hj]
  have he := pin_of_eq i h
  rw [show w i = x i-m i by simp [w]] at he
  exact he.symm

omit [Fintype Z] in
lemma centeredPart_sum (m x : I → Z → ℂ) :
    product x = ∑ s : Finset I, centeredPart m x s := by
  simpa only [centeredPart,sub_add_cancel] using product_add (fun i => x i - m i) m

def remainder (m x y : I → Z → ℂ) : (I → Z) → ℂ :=
  product x - ∑ i, pin m i *ᵥ y i

theorem remainder_eq (m x y : I → Z → ℂ) :
    remainder m x y =
      (product m - ∑ _i : I, product m) +
      ∑ i, pin m i *ᵥ (x i-y i) +
      ∑ s ∈ higher I, centeredPart m x s := by
  rw [remainder,centeredPart_sum m x,sum_split_sets]
  simp only [centeredPart_empty,centeredPart_singleton,Matrix.mulVec_sub,
    pin_apply,sum_sub_distrib]
  abel

end LogRank.ScaleModel
