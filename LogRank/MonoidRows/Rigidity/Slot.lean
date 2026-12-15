module
public import LogRank.MonoidRows.Rigidity.Lists

/-!
# Equal sums give equal parent unions on good pairs

At weak positions the label belongs to a short list. At strong positions
it avoids decodings from a listed partner and a sum of two list entries. Two pairs of
equal sum, with disjoint positions within each pair, therefore use exactly
the same positions. A single slot per sum suffices, with no
resampling or division by the weight of a sum.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidRows.Rigidity
open Finset Real
open scoped Classical

variable {G I : Type} [AddCommMonoid G] {D : ℕ} {L : ℝ}
  {dec : G → G → G} {M : G → Finset I} {W : I → Finset G} {p q : G × G}

def triples (dec : G → G → G) (S : Finset G) : Finset G :=
  (S ×ˢ (S ×ˢ S)).image fun p => dec p.2.2 (p.1 + p.2.1)

lemma triples_card (dec : G → G → G) {S : Finset G} (hs : (S.card : ℝ) ≤ exp L) :
    ((triples dec S).card : ℝ) ≤ exp (3 * L) := by
  have he : (triples dec S).card ≤ (S ×ˢ (S ×ˢ S)).card := card_image_le
  refine (Nat.cast_le.mpr he).trans ?_
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul,
    show 3 * L = L + (L + L) by ring, exp_add, exp_add]
  gcongr

structure Safe (D : ℕ) (dec : G → G → G) (M : G → Finset I) (W : I → Finset G) (a : G) : Prop where
  size : (M a).card ≤ D
  weak : ∀ i, i ∉ M a → a ∈ W i
  strong : ∀ i ∈ M a, a ∉ triples dec (W i)

structure Regular (D : ℕ) (dec : G → G → G) (M : G → Finset I) (W : I → Finset G) (p : G × G) : Prop where
  left : Safe D dec M W p.1
  right : Safe D dec M W p.2
  disj : Disjoint (M p.1) (M p.2)
  decode_left : dec p.2 (p.1+p.2) = p.1
  decode_right : dec p.1 (p.1+p.2) = p.2

lemma Regular.swap (h : Regular D dec M W p) : Regular D dec M W p.swap :=
  ⟨h.right, h.left, h.disj.symm, by simpa [add_comm] using h.decode_right,
    by simpa [add_comm] using h.decode_left⟩

variable [DecidableEq I]

lemma Regular.subset (hp : Regular D dec M W p) (hq : Regular D dec M W q)
    (he : p.1 + p.2 = q.1 + q.2) : M p.1 ⊆ M q.1 ∪ M q.2 := by
  intro i hi
  by_contra hn
  have ha := hq.left.weak i fun h => hn (mem_union_left _ h)
  have hb := hq.right.weak i fun h => hn (mem_union_right _ h)
  have hc := hp.right.weak i (disjoint_left.mp hp.disj hi)
  exact hp.left.strong i hi (mem_image.mpr ⟨(q.1, q.2, p.2),
    mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩, by dsimp; rw [← he, hp.decode_left]⟩)

lemma Regular.union_subset (hp : Regular D dec M W p) (hq : Regular D dec M W q)
    (he : p.1 + p.2 = q.1 + q.2) : M p.1 ∪ M p.2 ⊆ M q.1 ∪ M q.2 :=
  Finset.union_subset (hp.subset hq he) (hp.swap.subset hq ((add_comm _ _).trans he))

lemma Regular.union_eq (hp : Regular D dec M W p) (hq : Regular D dec M W q)
    (he : p.1 + p.2 = q.1 + q.2) : M p.1 ∪ M p.2 = M q.1 ∪ M q.2 :=
  Subset.antisymm (hp.union_subset hq he) (hq.union_subset hp he.symm)

def slot (D : ℕ) (dec : G → G → G) (M : G → Finset I) (W : I → Finset G) (r : G) : Finset I :=
  if h : ∃ q : G × G, Regular D dec M W q ∧ q.1 + q.2 = r then
    M h.choose.1 ∪ M h.choose.2
  else ∅

lemma Regular.slot_eq (hp : Regular D dec M W p) :
    slot D dec M W (p.1+p.2) = M p.1 ∪ M p.2 := by
  have h : ∃ q : G × G, Regular D dec M W q ∧ q.1 + q.2 = p.1 + p.2 := ⟨p, hp, rfl⟩
  rw [slot, dite_eq_left h]
  exact h.choose_spec.1.union_eq hp h.choose_spec.2

end LogRank.MonoidRows.Rigidity
