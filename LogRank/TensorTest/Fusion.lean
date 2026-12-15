module

public import LogRank.TensorTest.EdgeGram
public import LogRank.TensorTest.Spanning

/-!
# Compatibility of pair transport with later restrictions

A pair of proposed labels is first transported to a common space for
its key, then to the tensor coordinates of the union of two old edges.
Only later do we identify which new edges represent the labels, perhaps
on a smaller subgroup. The composite agrees with the factorization on
the new edges as soon as the paired features still span.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

variable {I G H K A B V : Type} [DecidableEq I] {J : I → Type}
  [∀ i, Fintype (J i)] [Fintype A] [Fintype B] {S T U : Finset I}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {X : ∀ i, H → EuclideanSpace ℂ (J i)}
  {x : G → EuclideanSpace ℂ A} {y : G → EuclideanSpace ℂ B}
  {r : G → V}

/-- The paired source still spans after restriction if it spanned
initially and the common key features still span. -/
lemma pair_restrict_spans (π : H → G)
    (hxy : Spans (fun g => kron (x g) (y g)))
    (hr : Spans (r ∘ π)) (hg : GramEq (fun g => kron (x g) (y g)) r) :
    Spans (fun h => kron (x (π h)) (y (π h))) :=
  Spans.comp_of_gram π hr hxy hg.symm

variable [Fintype I] (P : ∀ i, Probe (J i))

/-- Any isometry taking the paired features to the vertex tensor on
the union has the prescribed scalar tests. -/
lemma edgeEval_of_features {Z : ∀ i, G → EuclideanSpace ℂ (J i)}
    (F : EuclideanSpace ℂ (A × B) →ₗᵢ[ℂ] EdgeSpace J U)
    (hf : ∀ g, F (kron (x g) (y g)) = edgeFeature U Z g)
    (hx : Spans x) (hy : Spans y) (hxy : Spans (fun g => kron (x g) (y g)))
    (h : GramEq x (edgeFeature S Z)) (k : GramEq y (edgeFeature T Z))
    (hd : Disjoint S T) (hu : S ∪ T = U)
    (ω : (family P).Ω) (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B) :
    edgeEval P U ω (F (kron a b)) =
      edgeEval P S ω (transport hx h a) * edgeEval P T ω (transport hy k b) := by
  subst U
  rw [transport_unique hxy (h.edge_union k hd) hf]
  exact edgeEval_transport P hx hy hxy h k hd ω a b

/-- Evaluate the proposed pair in the original coordinates. After
restriction along `ι` the result factors over the new partition, with
exactly the same vertex tests. -/
theorem edgeEval_after_restrict (π : H → G) (ι : K → H)
    (hxy : Spans (fun g => kron (x g) (y g)))
    (hg : GramEq (fun g => kron (x g) (y g)) r)
    (hr : Spans (r ∘ π)) (hold : GramEq (r ∘ π) (edgeFeature U X))
    (hr' : Spans (r ∘ (π ∘ ι)))
    (hx : Spans (x ∘ (π ∘ ι))) (hy : Spans (y ∘ (π ∘ ι)))
    (h : GramEq (x ∘ (π ∘ ι)) (edgeFeature S (fun i => X i ∘ ι)))
    (k : GramEq (y ∘ (π ∘ ι)) (edgeFeature T (fun i => X i ∘ ι)))
    (hd : Disjoint S T) (hu : S ∪ T = U)
    (ω : (family P).Ω) (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B) :
    edgeEval P U ω (transport hr hold (transport hxy hg (kron a b))) =
      edgeEval P S ω (transport hx h a) * edgeEval P T ω (transport hy k b) := by
  refine edgeEval_of_features P ((transport hr hold).comp (transport hxy hg)) ?_
    hx hy (pair_restrict_spans (π ∘ ι) hxy hr' hg) h k hd hu ω a b
  intro t
  have h₁ := transport_apply hxy hg (π (ι t))
  have h₂ := transport_apply hr hold (ι t)
  exact (congrArg (transport hr hold) h₁).trans h₂

end LogRank.TensorTest
