module

public import LogRank.ScaleAlgebra.Marginal

/-!
# Regrouping the four intersections of two divisions
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A W : Type} [DecidableEq A] {E L U C R C₁ C₂ R₁ R₂ : Finset A}

lemma Division.interchange (h : Division E L U) (v : Division E C R)
    (hl : Division L C₁ R₁) (hu : Division U C₂ R₂) (hc : Division C C₁ C₂)
    (hr : Division R R₁ R₂) (X : Mat (Words W C)) (Y : Mat (Words W R)) :
    pull (h.words W).symm (v.combine X Y) =
      pull ((hl.words W).prodCongr (hu.words W))
        (interleave (pull (hc.words W).symm X) (pull (hr.words W).symm Y)) := by
  apply pull_injective (h.words W)
  rw [pull_cancel']
  ext x y
  change X (trim v.left x) (trim v.left y) * Y (trim v.right x) (trim v.right y) =
    X ((hc.words W).symm (hc.words W (trim v.left x)))
      ((hc.words W).symm (hc.words W (trim v.left y))) *
    Y ((hr.words W).symm (hr.words W (trim v.right x)))
      ((hr.words W).symm (hr.words W (trim v.right y)))
  simp only [Equiv.symm_apply_apply]

lemma Division.ptr_combine [Fintype W] (h : Division E L U) (v : Division E C R)
    (hl : Division L C₁ R₁) (hu : Division U C₂ R₂) (hc : Division C C₁ C₂)
    (hr : Division R R₁ R₂) (X : Mat (Words W C)) (Y : Mat (Words W R)) :
    ptr (pull (h.words W).symm (v.combine X Y)) =
      hu.combine (ptr (pull (hc.words W).symm X)) (ptr (pull (hr.words W).symm Y)) := by
  rw [h.interchange v hl hu hc hr,ptr_pull,interleave_ptr,Division.combine]

lemma Division.turn_words (h : Division E L U) (X : Mat (Words W E)) :
    turn (pull (h.words W).symm X) = pull (h.symm.words W).symm X := by
  have he : (Equiv.prodComm _ _).trans (h.words W).symm = (h.symm.words W).symm := by
    apply Equiv.symm_bijective.injective
    exact Equiv.ext fun _ => rfl
  change pull (Equiv.prodComm _ _) (pull (h.words W).symm _) = _
  rw [pull_comp,he]

variable [Fintype A] {S : Finset A} {p : Blocks A}

lemma insert_crossings (hc : C ∉ p) (hp : insert C p ∈ crossings S) :
    Mixed S C ∧ p ∈ crossings S ∧ Disjoint C (covered p) := by
  obtain ⟨ht,hm⟩ := mem_crossings.mp hp
  obtain ⟨_,hh,hd⟩ := (Packing.insert_iff hc).mp ht
  exact ⟨hm C (mem_insert_self _ _),mem_crossings.mpr
    ⟨hh,fun _ hx => hm _ (mem_insert_of_mem hx)⟩,hd⟩

omit [Fintype A] in
lemma sliced_insert (S C : Finset A) (p : Blocks A) :
    sliced S (insert C p) = insert (C ∩ S) (sliced S p) := by simp [sliced]

omit [Fintype A] in
lemma Division.slice (v : Division E C R) (S : Finset A) :
    Division (E ∩ S) (C ∩ S) (R ∩ S) :=
  ⟨Disjoint.mono inter_subset_left inter_subset_left v.disj,
    by rw [← union_inter_distrib_right,v.join]⟩

omit [Fintype A] in
lemma slice_division (v : Division E C (covered p)) (S : Finset A) (hl : E ∩ S = L) :
    Division L (C ∩ S) (covered (sliced S p)) := by
  rw [covered_sliced,← hl]
  exact v.slice S

omit [Fintype A] in
lemma blockTensor_mul [Fintype W] (D : Family A W) (hp : Packing p) (he : covered p = E) :
    blockTensor D E p * blockTensor D E p =
      blockTensor (fun C => D C * D C) E p := by
  induction p using Finset.induction_on generalizing E with
  | empty => rw [← he,covered_empty,blockTensor_empty,blockTensor_empty,Matrix.one_mul]
  | @insert C p hc ih =>
    obtain ⟨hn,hp,hd⟩ := (Packing.insert_iff hc).mp hp
    have hu : Division E C (covered p) := ⟨hd,(covered_insert _ _).symm.trans he⟩
    rw [blockTensor_insert D hu hn,blockTensor_insert _ hu hn,Division.combine_mul,ih hp rfl]

end LogRank.ScaleAlgebra
