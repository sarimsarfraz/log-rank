module

public import LogRank.GroupTests.Scalar
public import LogRank.GroupFusion.Transport

/-!
# Transporting a proposed pair

The coefficient vector is transported first to the common target and
then to the vertex coordinates of the old union. When a new partition
is known, the result factors pointwise into the two new scalar tests.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupTests

open GroupEntropy TensorTest GroupFusion Parent

variable {G A V : Type} [Group G] [Fintype G] [Fintype A] [DecidableEq V]
  {P : Table G A} {p : A → ℝ} {H K : Subgroup G} {a b c d : A}
  {w : V → A} {S T U : Finset V} (D : Data P p)

lemma Data.output_support (hp : IsLaw p) (hr : D.regular a b) (hq : D.Q a b c d ≠ 0) :
    p c ≠ 0 ∧ p d ≠ 0 := by
  have hin := D.support a b hr
  have hn (x y) := mul_nonneg (mul_nonneg (hp.1 x) (hp.1 y)) (D.swap.nonneg x y c d)
  have h : 0 < p c * p d := by
    calc
      _ < p a * p b * D.Q a b c d := mul_pos
        (mul_pos (lt_of_le_of_ne' (hp.1 _) hin.1) (lt_of_le_of_ne' (hp.1 _) hin.2))
        (lt_of_le_of_ne' (D.swap.nonneg _ _ _ _) hq)
      _ ≤ ∑ y, p a * p y * D.Q a y c d := single_le_sum (fun y _ => hn a y) (mem_univ b)
      _ ≤ ∑ x, ∑ y, p x * p y * D.Q x y c d :=
        single_le_sum (fun x _ => sum_nonneg fun y _ => hn x y) (mem_univ a)
      _ ≤ _ := D.swap.output c d
  exact ⟨left_ne_zero_of_mul h.ne', right_ne_zero_of_mul h.ne'⟩

lemma Data.W_norm (hp : IsLaw p) (hr : D.regular a b) (hq : D.Q a b c d ≠ 0) :
    ‖D.W a b (c, d)‖ = 1 := by
  obtain ⟨_, F, _, he⟩ := D.proposal a b hr c d hq
  obtain ⟨hc, hd⟩ := D.output_support hp hr hq
  rw [he, F.norm_map, norm_kron, D.unit c hc, D.unit d hd, one_mul]

def proposed (H : Subgroup G) (w : V → A) (U : Finset V) (a b : A) (e : A × A) :
    VertexSpace P w U :=
  placed P H w U (D.target a b) (D.W a b e)

lemma proposed_norm (hp : IsLaw p) (hr : D.regular a b) (hq : D.Q a b c d ≠ 0)
    (hs : Realized P H w U (D.target a b)) :
    ‖proposed D H w U a b (c, d)‖ = 1 := by
  rw [proposed, hs.placed_norm, D.W_norm hp hr hq]

lemma proposed_mean (hs : Realized P H w U (D.target a b)) :
    energy (tensorMean (joint (D.Q a b)) (fun e => (proposed D H w U a b e).ofLp)) =
      ‖D.mean a b‖ ^ 2 := by
  refine mean_energy _ (D.W a b) (transport hs.span hs.gram) _ ?_
  intro e _
  rw [proposed, hs.placed_eq]

variable [Fintype V]

lemma proposed_mul (n : ℕ) (hr : D.regular a b) (hq : D.Q a b c d ≠ 0)
    (hs : Realized P H w U (D.target a b)) (hc : Realized P H w S c) (hd : Realized P H w T d)
    (hst : Disjoint S T) (hu : S ∪ T = U) (ω : Ω P n w) :
    edgeEval (tests P n w) U ω (proposed D H w U a b (c, d)) =
      scalar D n H w S c ω * scalar D n H w T d ω := by
  obtain ⟨hcd, F, hf, he⟩ := D.proposal a b hr c d hq
  have hg : GramEq (P.feat (D.target a b)) (pairFeat P c d) := by
    intro s t
    rw [← hf, ← hf, F.inner_map_map]
  have hnew := Spans.comp_of_gram H.subtype hs.span hcd hg
  rw [proposed, hs.placed_eq, he, scalar, scalar, hc.placed_eq, hd.placed_eq]
  refine edgeEval_of_features (tests P n w) ((transport hs.span hs.gram).comp F) ?_
    hc.span hd.span hnew hc.gram hd.gram hst hu ω (D.T c) (D.T d)
  intro s
  exact (congrArg (transport hs.span hs.gram) (hf s)).trans (transport_apply _ _ s)

/-- The union scalar already computed on `H` still factors after a
restriction to `K`. The target must retain its spanning property there. -/
lemma proposed_mul_restrict (n : ℕ) (hr : D.regular a b) (hq : D.Q a b c d ≠ 0)
    (hs : Realized P H w U (D.target a b)) (hk : K ≤ H)
    (hs' : Realized P K w U (D.target a b)) (hc : Realized P K w S c)
    (hd : Realized P K w T d) (hst : Disjoint S T) (hu : S ∪ T = U) (ω : Ω P n w) :
    edgeEval (tests P n w) U ω (proposed D H w U a b (c, d)) =
      scalar D n K w S c ω * scalar D n K w T d ω := by
  rw [proposed, ← hs.same_placed hk hs']
  exact proposed_mul D n hr hq hs' hc hd hst hu ω

/-- Ready-to-use row estimate for any positive retained test event. -/
lemma ready (n : ℕ) (hp : IsLaw p) (hr : D.regular a b) (hs : Realized P H w U (D.target a b))
    (Z : Ω P n w → Prop) (x : Ω P n w → ℂ)
    {α u : ℝ} (ht : Good (edge (tests P n w) U) (u ^ 2) (α / 8))
    (hm : α ≤ avg (family (tests P n w)).p (fun ω => mark (Z ω)))
    (hx : ∀ ω, Z ω → x ω ≠ 0) :
    Ready (joint (D.Q a b)) (edge (tests P n w) U) Z x
      (fun e => (proposed D H w U a b e).ofLp) α u (‖D.mean a b‖ ^ 2) := by
  refine ⟨law_joint (D.swap.nonneg a b) (D.row a b hr), ht, hm, hx, ?_,
    (proposed_mean D hs).le⟩
  rintro ⟨c, d⟩ hq
  rw [energy, ← EuclideanSpace.norm_sq_eq, proposed_norm D hp hr hq hs, one_pow]

end LogRank.GroupTests
