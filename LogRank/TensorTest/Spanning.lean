module

public import LogRank.TensorTest.Gram

/-! Spanning after restriction. A family with the same Gram matrix
inherits spanning on a subset whenever it spans on the full set.
A spanning paired tensor also forces both factors to span, provided
the other coordinate type is nonempty. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

variable {S T V W I J : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

lemma Spans.comp_of_gram {x : S → V} {y : S → W} (π : T → S)
    (hx : Spans (x ∘ π)) (hy : Spans y) (h : GramEq x y) : Spans (y ∘ π) := by
  let L := Submodule.span ℂ (Set.range (y ∘ π))
  let F := transport (Spans.of_comp π hx) h
  have hf (v : V) : F v ∈ L := by
    refine hx.induction (p := fun z => F z ∈ L) ?_ (by simp) ?_ ?_ v
    · intro t
      rw [show F ((x ∘ π) t) = y (π t) from transport_apply _ _ _]
      exact Submodule.subset_span ⟨t, rfl⟩
    · intro a b ha hb
      rw [map_add]
      exact L.add_mem ha hb
    intro c a ha
    rw [map_smul]
    exact L.smul_mem c ha
  apply top_unique
  refine hy.ge.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨s, rfl⟩
  rw [← transport_apply (Spans.of_comp π hx) h s]
  exact hf _

lemma Spans.of_projection {x : S → V} {y : S → W} (hx : Spans x) (F : V →ₗ[ℂ] W)
    (hs : Function.Surjective F) (h : ∀ s, F (x s) ∈ Submodule.span ℂ (Set.range y)) :
    Spans y := by
  let L := Submodule.span ℂ (Set.range y)
  apply Submodule.eq_top_iff'.mpr
  intro w
  obtain ⟨v, rfl⟩ := hs w
  refine hx.induction (p := fun z => F z ∈ L) h (by simp) ?_ ?_ v
  · intro a b ha hb
    rw [map_add]
    exact L.add_mem ha hb
  intro c a ha
  rw [map_smul]
  exact L.smul_mem c ha

variable [Fintype I] [Fintype J]
  {x : S → EuclideanSpace ℂ I} {y : S → EuclideanSpace ℂ J}

private def sliceLeft (j : J) : EuclideanSpace ℂ (I × J) →ₗ[ℂ] EuclideanSpace ℂ I where
  toFun v := WithLp.toLp 2 (fun i => v (i, j))
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private def sliceRight (i : I) : EuclideanSpace ℂ (I × J) →ₗ[ℂ] EuclideanSpace ℂ J where
  toFun v := WithLp.toLp 2 (fun j => v (i, j))
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

lemma Spans.kron_left [Nonempty J] (h : Spans (fun s => TensorTest.kron (x s) (y s))) :
    Spans x := by
  let j : J := Classical.arbitrary _
  refine h.of_projection (sliceLeft j) (fun v => ⟨WithLp.toLp 2 (fun p => v p.1), rfl⟩) ?_
  intro s
  have he : sliceLeft j (TensorTest.kron (x s) (y s)) = y s j • x s := by
    apply PiLp.ext
    intro i
    exact mul_comm _ _
  change sliceLeft j (TensorTest.kron (x s) (y s)) ∈ _
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

lemma Spans.kron_right [Nonempty I] (h : Spans (fun s => TensorTest.kron (x s) (y s))) :
    Spans y := by
  let i : I := Classical.arbitrary _
  refine h.of_projection (sliceRight i) (fun v => ⟨WithLp.toLp 2 (fun p => v p.2), rfl⟩) ?_
  intro s
  change x s i • y s ∈ _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

end LogRank.TensorTest
