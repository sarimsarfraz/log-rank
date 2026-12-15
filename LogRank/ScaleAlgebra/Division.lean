module

public import LogRank.ScaleAlgebra.Split
public import LogRank.ScaleAlgebra.Transport

/-!
# Disjoint decompositions of finite slot sets
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A W : Type} {P Q E C D : Finset A}

def trim (h : C ⊆ E) (x : Words W E) : Words W C :=
  fun i => x ⟨i.val,h i.property⟩

def portionOf (C : Finset A) (x : A → W) : Words W C := fun i => x i.val

lemma trim_trim (h : C ⊆ D) (k : D ⊆ E) (x : Words W E) :
    trim h (trim k x) = trim (h.trans k) x := rfl

lemma trim_self (h : C ⊆ C) (x : Words W C) : trim h x = x := rfl

lemma trim_portion (h : C ⊆ D) (x : A → W) :
    trim h (portionOf D x) = portionOf C x := rfl

variable [DecidableEq A]

/-- An ordered pair of complementary subsets, relative to a set of slots. -/
structure Division (E C D : Finset A) : Prop where
  disj : Disjoint C D
  join : C ∪ D = E

namespace Division

lemma left (h : Division E C D) : C ⊆ E := h.join ▸ subset_union_left
lemma right (h : Division E C D) : D ⊆ E := h.join ▸ subset_union_right

lemma symm (h : Division E C D) : Division E D C := ⟨h.disj.symm,(union_comm _ _).trans h.join⟩

lemma insert (hd : Disjoint C D) : Division (C ∪ D) C D := ⟨hd,rfl⟩

lemma remaining (hs : C ⊆ E) : Division E C (E \ C) :=
  ⟨Finset.disjoint_left.mpr fun _ hp ht => (mem_sdiff.mp ht).2 hp,union_sdiff_of_subset hs⟩

def slots (h : Division E C D) : ↥C ⊕ ↥D ≃ ↥E :=
  (Equiv.Finset.union C D h.disj).trans (Equiv.subtypeEquiv (Equiv.refl A)
    (by intro a; simp only [Equiv.refl_apply,h.join]))

def words (h : Division E C D) (W : Type) : Words W E ≃ Words W C × Words W D :=
  splitWord W h.slots

lemma words_apply (h : Division E C D) (x : Words W E) :
    h.words W x = (trim h.left x,trim h.right x) := rfl

lemma symm_words_left (h : Division E C D) (z : Words W C × Words W D) :
    trim h.left ((h.words W).symm z) = z.1 := congrArg Prod.fst ((h.words W).apply_symm_apply z)

lemma symm_words_right (h : Division E C D) (z : Words W C × Words W D) :
    trim h.right ((h.words W).symm z) = z.2 := congrArg Prod.snd ((h.words W).apply_symm_apply z)

def combine (h : Division E C D) (X : Mat (Words W C)) (Y : Mat (Words W D)) :
    Mat (Words W E) := pull (h.words W) (X ⊗ₖ Y)

lemma combine_apply (h : Division E C D) (X : Mat (Words W C)) (Y : Mat (Words W D))
    (x y : Words W E) : h.combine X Y x y =
      X (trim h.left x) (trim h.left y) * Y (trim h.right x) (trim h.right y) := rfl

lemma combine_psd (h : Division E C D) [Fintype W]
    {X : Mat (Words W C)} {Y : Mat (Words W D)} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (h.combine X Y).PosSemidef := pull_psd _ (kron_psd hx hy)

lemma combine_pd (h : Division E C D) [Fintype W]
    {X : Mat (Words W C)} {Y : Mat (Words W D)} (hx : X.PosDef) (hy : Y.PosDef) :
    (h.combine X Y).PosDef := pull_pd _ (kron_pd hx hy)

lemma trace_combine (h : Division E C D) [Fintype W]
    (X : Mat (Words W C)) (Y : Mat (Words W D)) :
    (h.combine X Y).trace = X.trace * Y.trace := by
  rw [combine,trace_pull,trace_kronecker]

lemma combine_mul (h : Division E C D) [Fintype W]
    (X X' : Mat (Words W C)) (Y Y' : Mat (Words W D)) :
    h.combine X Y * h.combine X' Y' = h.combine (X * X') (Y * Y') := by
  rw [combine,combine,← pull_mul,← mul_kronecker_mul,combine]

variable [Fintype A]

lemma all (C : Finset A) : Division univ C Cᶜ := ⟨disjoint_compl_right,by simp⟩

lemma slices (E C : Finset A) : Division E (E ∩ C) (E ∩ Cᶜ) := by
  exact ⟨Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right,
    by rw [← inter_union_distrib_left]; simp⟩

lemma outside (E C : Finset A) : Division Eᶜ (C \ E) (Cᶜ \ E) := by
  refine ⟨Disjoint.mono sdiff_subset sdiff_subset disjoint_compl_right,?_⟩
  ext
  simp only [mem_union,mem_sdiff,mem_compl]
  tauto

omit [Fintype A] in
lemma remainder (C E : Finset A) : Division C (E ∩ C) (C \ E) := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · exact fun _ ht hs => (mem_sdiff.mp hs).2 (mem_inter.mp ht).1
  · ext
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto

end Division

variable [Fintype A]

omit [DecidableEq A] in
def allWords (A W : Type) [Fintype A] : (A → W) ≃ Words W (univ : Finset A) where
  toFun := portionOf univ
  invFun x := fun i => x ⟨i,mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma all_cut (C : Finset A) :
    (allWords A W).trans ((Division.all C).words W) = cutWords W C := Equiv.ext fun _ => rfl

lemma complement_eq (E : Finset A) : univ \ E = Eᶜ := by ext; simp

end LogRank.ScaleAlgebra
