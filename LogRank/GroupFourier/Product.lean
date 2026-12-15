module

public import LogRank.GroupFourier.Gram
public import LogRank.GroupTests.Scalar
public import LogRank.GroupEntropy.Pairs

/-!
# Products of matrix coefficients

Contraction works for all pairs. When the two image maps are jointly
surjective the product lives in exactly one irreducible block, including
the case of a trivial factor. Its coefficient is an isometric transport.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


open GroupTests TensorTest

lemma pair_gram (a b : A) :
    P.HasGram (pairFeat P a b) (P.transition a b).mass := by
  intro g h
  rw [pairFeat, pairFeat, inner_kron, P.feat_inner, P.feat_inner]
  unfold theta
  rw [← P.normal_apply, P.normal_transition, P.normal_atom, P.normal_atom]

lemma pair_readout {a b : A} (u : P.Space a) (v : P.Space b) :
    readout (pairFeat P a b) (kron u v) = P.expand a u * P.expand b v := by
  ext g
  rw [readout, pairFeat, inner_kron, Pi.mul_apply, expand_apply, expand_apply]

theorem magnitude_product {a b : A} (u : P.Space a) (v : P.Space b) :
    P.magnitude (P.expand a u * P.expand b v) ≤ ‖u‖ * ‖v‖ := by
  rw [← P.pair_readout, ← norm_kron]
  exact (P.pair_gram a b).contract (P.transition a b).isLaw _

lemma key_injective : Function.Injective P.key := by
  intro a b h
  exact P.chi_injective (congrArg Additive.toMul h)

lemma pair_target {a b : A} (h : P.PairFull ⊤ a b) :
    ∃ z, P.key a + P.key b = P.key z := by
  obtain ⟨z,hz⟩ := (P.transition a b).exists_pos
  refine ⟨z, congrArg Additive.ofMul (funext ?_)⟩
  exact P.full_tensor inf_le_right ((P.pair_iff ⊤ a b).mp h).2 hz

lemma pair_span {a b : A} (h : P.PairFull ⊤ a b) :
    Spans (pairFeat P a b) := by
  have ha : Spans (P.feat a) := P.span_feat a
  refine ha.kron (P.span_feat b) ?_
  intro x y
  obtain ⟨g,_,hx,hy⟩ := h x y
  exact ⟨g, feat_congr a hx, feat_congr b hy⟩

lemma expand_transport {a b z : A} (u : P.Space a) (v : P.Space b)
    (F : PairSpace P a b →ₗᵢ[ℂ] P.Space z)
    (hF : ∀ g, F (pairFeat P a b g) = P.feat z g) :
    P.expand a u * P.expand b v = P.expand z (F (kron u v)) := by
  rw [← P.pair_readout]
  ext g
  rw [readout, expand_apply, ← hF, F.inner_map_map]

lemma product_hat {a b z : A} (h : P.PairFull ⊤ a b) (hk : P.key a + P.key b = P.key z)
    (u : P.Space a) (v : P.Space b) :
    P.hat z (P.expand a u * P.expand b v) =
      transport (P.pair_span h) (gram_of_key hk) (kron u v) := by
  rw [P.expand_transport u v _ (transport_apply (P.pair_span h) (gram_of_key hk)), hat_expand]

lemma product_vanish {a b z : A} (h : P.PairFull ⊤ a b) (hk : P.key a + P.key b ≠ P.key z)
    (u : P.Space a) (v : P.Space b) :
    P.hat z (P.expand a u * P.expand b v) = 0 := by
  obtain ⟨w, he⟩ := P.pair_target h
  have hw : w ≠ z := fun e => hk (he.trans (congrArg P.key e))
  rw [P.expand_transport u v _ (transport_apply (P.pair_span h) (gram_of_key he)),
    P.hat_expand_ne hw]

end LogRank.GroupEntropy.Table
