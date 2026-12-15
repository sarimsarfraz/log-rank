module

public import LogRank.TensorTest.Edges
public import LogRank.TensorTest.Gram

/-!
# Gram transport on edges

Each vertex carries a family of feature vectors. An edge carries their
pointwise tensor product. Equality of the source Gram matrix with the
product of the vertex Gram matrices gives an isometry. It survives any
restriction that leaves the source spanning. A disjoint pair of edges
with spanning paired source has multiplicative scalar tests.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

variable {I G H A B : Type} [DecidableEq I] {J : I → Type}
  [∀ i, Fintype (J i)] [Fintype A] [Fintype B] {S T : Finset I}
  {X : ∀ i, G → EuclideanSpace ℂ (J i)}
  {x : G → EuclideanSpace ℂ A} {y : G → EuclideanSpace ℂ B}

abbrev EdgeSpace (J : I → Type) (S : Finset I) := EuclideanSpace ℂ (∀ i : S, J i)

/-- The vertex ranges need not be irreducible or jointly spanning on
the indexing group. -/
def edgeFeature (S : Finset I) (X : ∀ i, G → EuclideanSpace ℂ (J i)) (g : G) :
    EdgeSpace J S :=
  WithLp.toLp 2 (fun j => ∏ i : S, X i g (j i))

omit [DecidableEq I] [∀ i, Fintype (J i)] in
@[simp] lemma edgeFeature_apply (S : Finset I) (X : ∀ i, G → EuclideanSpace ℂ (J i))
    (g : G) (j : ∀ i : S, J i) :
    edgeFeature S X g j = ∏ i : S, X i g (j i) := rfl

lemma inner_edgeFeature (S : Finset I) (X : ∀ i, G → EuclideanSpace ℂ (J i)) (g h : G) :
    inner ℂ (edgeFeature S X g) (edgeFeature S X h) =
      ∏ i ∈ S, inner ℂ (X i g) (X i h) := by
  rw [← prod_coe_sort]
  simp only [PiLp.inner_apply, edgeFeature_apply, RCLike.inner_apply, map_prod,
    ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : S) a =>
    X i h a * starRingEnd ℂ (X i g a))).symm

lemma gram_edge (h : ∀ g k, inner ℂ (x g) (x k) =
    ∏ i ∈ S, inner ℂ (X i g) (X i k)) : GramEq x (edgeFeature S X) := by
  intro g k
  exact (h g k).trans (inner_edgeFeature _ _ _ _).symm

lemma GramEq.edge_union (h : GramEq x (edgeFeature S X)) (k : GramEq y (edgeFeature T X))
    (hd : Disjoint S T) :
    GramEq (fun g => TensorTest.kron (x g) (y g)) (edgeFeature (S ∪ T) X) := by
  intro g g'
  rw [inner_kron, h, k, inner_edgeFeature, inner_edgeFeature, inner_edgeFeature, prod_union hd]

def unionIso (J : I → Type) [∀ i, Fintype (J i)] (hd : Disjoint S T) :
    EuclideanSpace ℂ ((∀ i : S, J i) × (∀ i : T, J i)) ≃ₗᵢ[ℂ] EdgeSpace J (S ∪ T) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piFinsetUnion J hd)

lemma unionIso_apply (hd : Disjoint S T) (v : EuclideanSpace ℂ ((∀ i : S, J i) × (∀ i : T, J i)))
    (j : ∀ i : S, J i) (k : ∀ i : T, J i) :
    unionIso J hd v (Equiv.piFinsetUnion J hd (j, k)) = v (j, k) := by
  let e := Equiv.piFinsetUnion J hd
  change v (e.symm (e (j, k))) = _
  rw [e.symm_apply_apply]

lemma unionIso_feature (hd : Disjoint S T) (X : ∀ i, G → EuclideanSpace ℂ (J i)) (g : G) :
    unionIso J hd (kron (edgeFeature S X g) (edgeFeature T X g)) = edgeFeature (S ∪ T) X g := by
  apply PiLp.ext
  intro a
  obtain ⟨⟨j,k⟩, rfl⟩ := (Equiv.piFinsetUnion J hd).surjective a
  rw [unionIso_apply, kron_apply, edgeFeature_apply, edgeFeature_apply, edgeFeature_apply,
    ← (Equiv.Finset.union S T hd).prod_comp, Fintype.prod_sum_type]
  congr 1
  · apply prod_congr rfl
    intro i _
    rw [Equiv.Finset.union_inl, Equiv.piFinsetUnion_left J hd i.2]
  · apply prod_congr rfl
    intro i _
    rw [Equiv.Finset.union_inr, Equiv.piFinsetUnion_right J hd i.2]

theorem transport_edge (hx : Spans x) (hy : Spans y)
    (hxy : Spans (fun g => kron (x g) (y g))) (h : GramEq x (edgeFeature S X))
    (k : GramEq y (edgeFeature T X)) (hd : Disjoint S T)
    (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B) :
    transport hxy (h.edge_union k hd) (kron a b) =
      unionIso J hd (kron (transport hx h a) (transport hy k b)) := by
  have he : (unionIso J hd).toLinearIsometry.comp (transport hxy (h.kron k)) =
      transport hxy (h.edge_union k hd) := by
    apply transport_unique
    intro g
    change unionIso J hd (transport hxy (h.kron k) (kron (x g) (y g))) = _
    rw [show transport hxy (h.kron k) (kron (x g) (y g)) =
      kron (edgeFeature S X g) (edgeFeature T X g) from transport_apply _ _ g]
    exact unionIso_feature hd X g
  rw [← he]
  exact congrArg (unionIso J hd) (transport_kron hx hy hxy h k a b)

variable [Fintype I] (P : ∀ i, Probe (J i))

def edgeEval (S : Finset I) (ω : (family P).Ω) (v : EdgeSpace J S) : ℂ :=
  contract ((edge P S).g ω) v.ofLp

lemma edgeEval_union (hd : Disjoint S T) (ω : (family P).Ω)
    (a : EdgeSpace J S) (b : EdgeSpace J T) :
    edgeEval P (S ∪ T) ω (unionIso J hd (kron a b)) = edgeEval P S ω a * edgeEval P T ω b := by
  apply edge_contract P hd
  intro j k
  exact (unionIso_apply hd (kron a b) j k).trans (kron_apply _ _ _ _)

theorem edgeEval_transport (hx : Spans x) (hy : Spans y)
    (hxy : Spans (fun g => kron (x g) (y g))) (h : GramEq x (edgeFeature S X))
    (k : GramEq y (edgeFeature T X)) (hd : Disjoint S T) (ω : (family P).Ω)
    (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B) :
    edgeEval P (S ∪ T) ω (transport hxy (h.edge_union k hd) (kron a b)) =
      edgeEval P S ω (transport hx h a) * edgeEval P T ω (transport hy k b) := by
  rw [transport_edge hx hy hxy h k hd, edgeEval_union P hd]

theorem edgeEval_restrict (π : H → G) (hx : Spans x) (h : GramEq x (edgeFeature S X))
    (hπ : Spans (x ∘ π)) (ω : (family P).Ω) (a : EuclideanSpace ℂ A) :
    edgeEval P S ω (transport hπ (h.comp π) a) = edgeEval P S ω (transport hx h a) := by
  rw [transport_restrict π hx h hπ]

end LogRank.TensorTest
