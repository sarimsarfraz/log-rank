module

public import LogRank.ScaleAlgebra.Division
public import LogRank.ScaleAlgebra.Constants

/-!
# Products of operators over the blocks of a partition
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

abbrev Family (A W : Type) := (E : Finset A) → Mat (Words W E)

variable {A W : Type} {E C L U : Finset A} {p q : Blocks A}

structure Admissible [DecidableEq A] [Fintype W] (D : Family A W) : Prop where
  pd : ∀ E, (D E).PosDef
  bound : ∀ E, fnorm (D E) ≤ 1

variable [DecidableEq A]

/-- A block entry extended to words on the ambient set of slots. -/
def blockEntry (D : Family A W) (E C : Finset A) (x y : Words W E) : ℝ :=
  if h : C ⊆ E then D C (trim h x) (trim h y) else 0

def blockTensor (D : Family A W) (E : Finset A) (p : Blocks A) : Mat (Words W E) :=
  Matrix.of fun x y => ∏ C ∈ p, blockEntry D E C x y

lemma blockEntry_of_subset (D : Family A W) (h : C ⊆ E) (x y : Words W E) :
    blockEntry D E C x y = D C (trim h x) (trim h y) := by
  simp [blockEntry,h]

lemma blockEntry_trim (D : Family A W) (h : C ⊆ L) (k : L ⊆ E) (x y : Words W E) :
    blockEntry D E C x y = blockEntry D L C (trim k x) (trim k y) := by
  rw [blockEntry_of_subset D (h.trans k),blockEntry_of_subset D h,trim_trim,trim_trim]

lemma blockTensor_apply (D : Family A W) (E : Finset A) (p : Blocks A) (x y : Words W E) :
    blockTensor D E p x y = ∏ C ∈ p, blockEntry D E C x y := rfl

@[simp] lemma blockTensor_empty (D : Family A W) [DecidableEq (Words W (∅ : Finset A))] :
    blockTensor D ∅ ∅ = 1 := by
  ext x y
  simp [blockTensor_apply,Matrix.one_apply,Subsingleton.elim x y]

@[simp] lemma blockTensor_single (D : Family A W) (C : Finset A) :
    blockTensor D C {C} = D C := by
  ext x y
  rw [blockTensor_apply,prod_singleton,blockEntry_of_subset D (subset_refl _),trim_self,trim_self]

lemma blockTensor_union (D : Family A W) (h : Division E L U)
    (hl : covered p = L) (hu : covered q = U) (hp : Packing p) :
    blockTensor D E (p ∪ q) = h.combine (blockTensor D L p) (blockTensor D U q) := by
  have hd : Disjoint p q := packing_disjoint hp (by rw [hl,hu]; exact h.disj)
  ext x y
  rw [blockTensor_apply,prod_union hd,Division.combine_apply,blockTensor_apply,blockTensor_apply]
  congr 1
  · exact prod_congr rfl fun C hc =>
      blockEntry_trim D (by rw [← hl]; exact subset_covered hc) h.left x y
  exact prod_congr rfl fun C hc =>
    blockEntry_trim D (by rw [← hu]; exact subset_covered hc) h.right x y

lemma blockTensor_insert (D : Family A W) (h : Division E C (covered p)) (hc : C.Nonempty) :
    blockTensor D E (insert C p) = h.combine (D C) (blockTensor D (covered p) p) := by
  rw [← singleton_union,blockTensor_union D h (covered_single C) rfl (packing_single hc),
    blockTensor_single]

variable [Fintype W] {D : Family A W}

lemma empty_norm : fnorm (1 : Mat (Words W (∅ : Finset A))) = 1 := by
  have hh : Fintype.card (Words W (∅ : Finset A)) = 1 := by
    simp [Words]
  rw [fnorm,← ip_self,ip,transpose_one,Matrix.one_mul,trace_one,hh]
  simp

lemma blockTensor_valid (h : Admissible D) (hp : Packing p) (he : covered p = E) :
    (blockTensor D E p).PosDef ∧ fnorm (blockTensor D E p) ≤ 1 := by
  induction p using Finset.induction_on generalizing E with
  | empty =>
    rw [← he,covered_empty,blockTensor_empty]
    exact ⟨PosDef.one,empty_norm.le⟩
  | @insert C p hc ih =>
    obtain ⟨hn,hp,hd⟩ := (Packing.insert_iff hc).mp hp
    have hu : Division E C (covered p) := ⟨hd,(covered_insert _ _).symm.trans he⟩
    obtain ⟨hp',hb⟩ := ih hp rfl
    rw [blockTensor_insert D hu hn]
    refine ⟨hu.combine_pd (h.pd C) hp',?_⟩
    rw [Division.combine,pull,fnorm_via,fnorm_kron]
    exact (mul_le_of_le_one_right (fnorm_nn _) hb).trans (h.bound C)

lemma blockTensor_pd (h : Admissible D) (hp : Packing p) (he : covered p = E) :
    (blockTensor D E p).PosDef := (blockTensor_valid h hp he).1

lemma blockTensor_bound (h : Admissible D) (hp : Packing p) (he : covered p = E) :
    fnorm (blockTensor D E p) ≤ 1 := (blockTensor_valid h hp he).2

end LogRank.ScaleAlgebra
