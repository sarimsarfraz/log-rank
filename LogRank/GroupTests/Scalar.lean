module

public import LogRank.GroupTests.Data
public import LogRank.TensorTest.Fusion
public import LogRank.GroupEntropy.Independence

/-!
# Concrete scalar tests on a family of vertices

At a fixed discrete input each vertex has a label of the original
group. We realize an edge by its normalized character equation on a
subgroup and the spanning property of the edge's source features.
The tensor target can have larger dimension and need not be irreducible.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupTests

open GroupEntropy TensorTest

variable {G A V : Type} [Group G] [Fintype G] [Fintype A] [DecidableEq V]
  {P : Table G A} {p : A → ℝ} {H K : Subgroup G} {a b r : A}

lemma feat_congr (a : A) {g h : G} (he : (P.rep a).mat g = (P.rep a).mat h) :
    P.feat a g = P.feat a h := by
  ext ij
  rw [P.feat_apply, P.feat_apply, he]

lemma full_spans (ha : (P.rep a).Full H) :
    Spans (P.feat a ∘ H.subtype) := by
  have hx : Spans (P.feat a) := P.span_feat a
  apply hx.comp
  intro g
  obtain ⟨h, hh, he⟩ := ha g
  exact ⟨⟨h, hh⟩, feat_congr a he⟩

lemma pair_spans (hp : P.PairFull H a b) :
    Spans (pairFeat P a b ∘ H.subtype) := by
  have ha := full_spans ((P.pair_iff H a b).mp hp).1
  have hb := full_spans ((P.pair_iff H b a).mp (P.pair_comm H a b hp)).1
  refine ha.kron hb ?_
  intro s t
  obtain ⟨g, hg, hs, ht⟩ := hp s t
  exact ⟨⟨g, hg⟩, feat_congr _ hs, feat_congr _ ht⟩

lemma theta_of_key (he : P.key a + P.key b = P.key r) (g : G) :
    P.theta a g * P.theta b g = P.theta r g := by
  have h (x : G) : P.chi a x * P.chi b x = P.chi r x :=
    congrFun (congrArg Additive.toMul he) x
  have hd := h 1
  simp only [P.chi_one] at hd
  rw [Table.theta, Table.theta, Table.theta, div_mul_div_comm, h, hd]

lemma gram_of_key (he : P.key a + P.key b = P.key r) :
    GramEq (pairFeat P a b) (P.feat r) := by
  intro g h
  rw [pairFeat, pairFeat, inner_kron, P.feat_inner, P.feat_inner, P.feat_inner, theta_of_key he]

abbrev Coords (P : Table G A) (w : V → A) (v : V) := P.Coords (w v)
abbrev VertexSpace (P : Table G A) (w : V → A) (S : Finset V) := EdgeSpace (Coords P w) S

def vertices (P : Table G A) (H : Subgroup G) (w : V → A)
    (v : V) (s : H) : P.Space (w v) := P.feat (w v) s

/-- The input spans and its Gram matrix equals the Gram matrix of
the tensor of vertex features. -/
structure Realized (P : Table G A) (H : Subgroup G) (w : V → A) (S : Finset V) (a : A) : Prop where
  span : Spans (P.feat a ∘ H.subtype)
  gram : GramEq (P.feat a ∘ H.subtype) (edgeFeature S (vertices P H w))

variable {w : V → A} {S T U : Finset V}

lemma realized_of_theta (ha : (P.rep a).Full H)
    (he : ∀ g ∈ H, P.theta a g = ∏ i ∈ S, P.theta (w i) g) : Realized P H w S a := by
  refine ⟨full_spans ha, gram_edge ?_⟩
  intro g h
  simp only [Function.comp_apply, vertices, Subgroup.coe_subtype, P.feat_inner]
  exact he _ (H.mul_mem g.2 (H.inv_mem h.2))

lemma Realized.pair (ha : Realized P H w S a) (hb : Realized P H w T b)
    (hd : Disjoint S T) (hp : P.PairFull H a b) (hk : P.key a + P.key b = P.key r) :
    Realized P H w (S ∪ T) r := by
  have hg := gram_of_key hk
  exact ⟨Spans.comp_of_gram H.subtype (pair_spans hp) (P.span_feat r) hg,
    (hg.symm.comp H.subtype).trans (ha.gram.edge_union hb.gram hd)⟩

/-- The zero fallback is used only outside the retained input event. -/
def placed (P : Table G A) (H : Subgroup G) (w : V → A) (S : Finset V) (a : A)
    (v : P.Space a) : VertexSpace P w S :=
  if h : Realized P H w S a then transport h.span h.gram v else 0

lemma Realized.placed_eq (h : Realized P H w S a) (v : P.Space a) :
    placed P H w S a v = transport h.span h.gram v := dite_eq_left h

lemma Realized.placed_norm (h : Realized P H w S a) (v : P.Space a) :
    ‖placed P H w S a v‖ = ‖v‖ := by rw [h.placed_eq, LinearIsometry.norm_map]

lemma Realized.restrict (h : Realized P H w S a) (hk : K ≤ H)
    (ha : (P.rep a).Full K) : Realized P K w S a :=
  ⟨full_spans ha, h.gram.comp (fun t : K => (⟨t, hk t.2⟩ : H))⟩

lemma Realized.same_placed (h : Realized P H w S a) (hk : K ≤ H)
    (h' : Realized P K w S a) (v : P.Space a) :
    placed P K w S a v = placed P H w S a v := by
  rw [h.placed_eq, h'.placed_eq]
  apply DFunLike.congr_fun
  exact transport_restrict (fun t : K => (⟨t, hk t.2⟩ : H)) h.span h.gram h'.span

variable [Fintype V]

def tests (P : Table G A) (n : ℕ) (w : V → A) (v : V) : Probe (Coords P w v) :=
  probes (P.Coords (w v)) n

abbrev Ω (P : Table G A) (n : ℕ) (w : V → A) := (family (tests P n w)).Ω

def scalar (D : Data P p) (n : ℕ) (H : Subgroup G) (w : V → A) (S : Finset V)
    (a : A) (ω : Ω P n w) : ℂ :=
  edgeEval (tests P n w) S ω (placed P H w S a (D.T a))

lemma scalar_restrict (D : Data P p) (n : ℕ) (h : Realized P H w S a) (hk : K ≤ H)
    (h' : Realized P K w S a) (ω : Ω P n w) :
    scalar D n K w S a ω = scalar D n H w S a ω := by
  rw [scalar, scalar, h.same_placed hk h']

end LogRank.GroupTests
