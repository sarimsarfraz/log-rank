module
public import LogRank.Stretched.Square.Monomial

/-!
# Equal sums give equal monomial products on good pairs

At weak positions the label belongs to a short list. At strong positions
it avoids the set of sums of two list entries minus a third. Two pairs of
equal sum, with disjoint positions within each pair, therefore use exactly
the same positions. A single exponent vector per sum suffices, with no
resampling or division by the weight of a sum.
-/

@[expose] public section
noncomputable section
namespace LogRank.Stretched.Square
open Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {D : ℕ} {L : ℝ}

def triples (S : Finset G) : Finset G :=
  (S ×ˢ (S ×ˢ S)).image fun p => p.1 + p.2.1 - p.2.2

omit [Fintype G] in
lemma triples_card {S : Finset G} (hs : (S.card : ℝ) ≤ exp L) :
    ((triples S).card : ℝ) ≤ exp (3 * L) := by
  have he : (triples S).card ≤ (S ×ˢ (S ×ˢ S)).card := card_image_le
  refine (Nat.cast_le.mpr he).trans ?_
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul,
    show 3 * L = L + (L + L) by ring, exp_add, exp_add]
  gcongr

structure Safe (D : ℕ) (M : G → Finset I) (W : I → Finset G) (a : G) : Prop where
  size : (M a).card ≤ D
  weak : ∀ i, i ∉ M a → a ∈ W i
  strong : ∀ i ∈ M a, a ∉ triples (W i)

structure Regular (D : ℕ) (M : G → Finset I) (W : I → Finset G) (p : G × G) : Prop where
  left : Safe D M W p.1
  right : Safe D M W p.2
  disj : Disjoint (M p.1) (M p.2)

def good (D : ℕ) (M : G → Finset I) (W : I → Finset G) : Finset (G × G) :=
  univ.filter (Regular D M W)

variable {M : G → Finset I} {W : I → Finset G} {p q : G × G}

omit [Fintype I] [DecidableEq I] in
@[simp] lemma mem_good : p ∈ good D M W ↔ Regular D M W p :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma good_subset : good D M W ⊆ active (sets I D) M := by
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _, mem_product.mpr
    ⟨(mem_sets _).mpr (mem_good.mp hp).left.size, (mem_sets _).mpr (mem_good.mp hp).right.size⟩⟩

section
omit [Fintype I] [Fintype G]

omit [DecidableEq I] in
lemma Regular.swap (h : Regular D M W p) : Regular D M W p.swap :=
  ⟨h.right, h.left, h.disj.symm⟩

lemma Regular.subset (hp : Regular D M W p) (hq : Regular D M W q)
    (he : p.1 + p.2 = q.1 + q.2) : M p.1 ⊆ M q.1 ∪ M q.2 := by
  intro i hi
  by_contra hn
  have ha := hq.left.weak i fun h => hn (mem_union_left _ h)
  have hb := hq.right.weak i fun h => hn (mem_union_right _ h)
  have hc := hp.right.weak i (disjoint_left.mp hp.disj hi)
  exact hp.left.strong i hi (mem_image.mpr ⟨(q.1, q.2, p.2),
    mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩, by dsimp; rw [← he, add_sub_cancel_right]⟩)

lemma Regular.union_subset (hp : Regular D M W p) (hq : Regular D M W q)
    (he : p.1 + p.2 = q.1 + q.2) : M p.1 ∪ M p.2 ⊆ M q.1 ∪ M q.2 :=
  Finset.union_subset (hp.subset hq he) (hp.swap.subset hq ((add_comm _ _).trans he))

lemma Regular.code_eq (hp : Regular D M W p) (hq : Regular D M W q)
    (he : p.1 + p.2 = q.1 + q.2) :
    Inventory.code (pair M p) = Inventory.code (pair M q) := by
  have hu := Subset.antisymm (hp.union_subset hq he) (hq.union_subset hp he.symm)
  rw [Inventory.code_disjoint hp.disj, Inventory.code_disjoint hq.disj]
  exact congrArg Inventory.incidence hu

end

def tag (D : ℕ) (M : G → Finset I) (W : I → Finset G) (s : G) : I → ZMod 4 :=
  if h : ∃ p : G × G, Regular D M W p ∧ p.1 + p.2 = s then
    Inventory.code (pair M h.choose)
  else 0

omit [Fintype I] in
lemma tag_eq (hp : p ∈ good D M W) :
    Inventory.code (pair M p) = tag D M W (p.1 + p.2) := by
  have h : ∃ q : G × G, Regular D M W q ∧ q.1 + q.2 = p.1 + p.2 :=
    ⟨p, mem_good.mp hp, rfl⟩
  rw [tag, dite_eq_left h]
  exact (mem_good.mp hp).code_eq h.choose_spec.1 h.choose_spec.2.symm

end LogRank.Stretched.Square
