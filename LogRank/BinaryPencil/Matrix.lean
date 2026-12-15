module
public import LogRank.BinaryPencil.Average
public import LogRank.BinaryPencil.Spec

/-! From an additive family of maps to binary matrices. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]


open Module Matrix

lemma rank_lin (A : Matrix U V F) :
    A.rank = finrank F (toLin' A).range := by
  rw [rank_eq_finrank_range_toLin A (Pi.basisFun F U) (Pi.basisFun F V),
    toLin_eq_toLin']

lemma rank_sub (A B : Matrix U V F) : (A-B).rank ≤ A.rank + B.rank := by
  rw [rank_lin,rank_lin,rank_lin,map_sub]
  let P := (toLin' A).range
  let Q := (toLin' B).range
  have h : (toLin' A - toLin' B).range ≤ P ⊔ Q := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,Q.neg_mem ⟨x,rfl⟩,(sub_eq_add_neg _ _).symm⟩
  have hs := Submodule.finrank_sup_add_finrank_inf_eq P Q
  exact (Submodule.finrank_mono h).trans ((Nat.le_add_right _ _).trans hs.le)

omit [Fintype U] [Fintype V] in
lemma pencil_zero (A : I → Matrix U V F) : pencil A 0 = 0 := by
  simp [pencil]

omit [Fintype U] [Fintype V] in
lemma pencil_add (A : I → Matrix U V F) (z w : I → F) :
    pencil A (z+w) = pencil A z + pencil A w := by
  simp [pencil,add_smul,sum_add_distrib]

omit [Fintype U] [Fintype V] in
lemma pencil_single (A : I → Matrix U V F) (i : I) :
    pencil A (Pi.single i 1) = A i := by
  simp [pencil,Pi.single_apply,ite_smul]

theorem matrix_compression : MatrixCompression := by
  intro I U V _ _ _ A s hs
  let L : (I → F) →+ ((V → F) →ₗ[F] (U → F)) :=
    { toFun := fun z => toLin' (pencil A z)
      map_zero' := by simp only [pencil_zero,map_zero]
      map_add' := by intro z w; simp only [pencil_add,map_add] }
  have hr (i) : finrank F (L i).range ≤ s := (rank_lin _).symm.le.trans (hs i)
  obtain ⟨W,Z,h,hc⟩ := bounded_compression L hr
  refine ⟨W,Z,?_,hc⟩
  intro i y hy
  have he : L (Pi.single i 1) = toLin' (A i) := by simp [L,pencil_single]
  have ht := h (Pi.single i 1)
  rw [he] at ht
  exact ht (Submodule.mem_map_of_mem hy)

end LogRank.BinaryPencil
