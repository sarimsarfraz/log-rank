module
public import LogRank.MixedAnd.PrivateDegree.Public

/-!
# Monochromatic covers with arbitrary output labels

A projection can be reported when it meets at most three quarters of
the remaining rectangles on that side. If neither player can report,
each surviving input has a rectangle meeting more than half of the
family on both sides simultaneously. Any two such rectangles meet a
common member of the family, so their colors agree.
-/

@[expose] public section
noncomputable section
namespace LogRank.MatchingCover
open Finset PrivateDegree
open scoped Classical

variable {X Y Z A : Type} {f : X → Y → Z}
  {U : Finset X} {V : Finset Y} {P : A → Finset X} {Q : A → Finset Y}
  {E : Finset A} {a b : A} {d k : ℕ}

def Covers (P : A → Finset X) (Q : A → Finset Y) (E : Finset A)
    (U : Finset X) (V : Finset Y) :=
  ∀ x ∈ U, ∀ y ∈ V, ∃ a ∈ E, x ∈ P a ∧ y ∈ Q a

def Mono (f : X → Y → Z) (P : A → Finset X) (Q : A → Finset Y) (E : Finset A) :=
  ∀ a ∈ E, ∀ x ∈ P a, ∀ y ∈ Q a, ∀ x' ∈ P a, ∀ y' ∈ Q a, f x y = f x' y'

def meets (P : A → Finset X) (E : Finset A) (a : A) :=
  E.filter fun b => ¬Disjoint (P a) (P b)

def cheap (P : A → Finset X) (E : Finset A) :=
  E.filter fun a => 4*(meets P E a).card ≤ 3*E.card

def silent (P : A → Finset X) (E : Finset A) (U : Finset X) :=
  U.filter fun x => ∀ a ∈ cheap P E, x ∉ P a

lemma report (P : A → Finset X) (E : Finset A) (U : Finset X) :
    ∀ x ∈ U, x ∈ silent P E U ∨ ∃ a ∈ cheap P E, x ∈ U ∩ P a := by
  intro x hx
  by_cases h : ∀ a ∈ cheap P E, x ∉ P a
  · exact .inl (mem_filter.mpr ⟨hx,h⟩)
  push Not at h
  obtain ⟨a,ha,hx'⟩ := h
  exact .inr ⟨a,ha,mem_inter.mpr ⟨hx,hx'⟩⟩

lemma Covers.left (h : Covers P Q E U V) (a : A) :
    Covers P Q (meets P E a) (U ∩ P a) V := by
  intro x hx y hy
  obtain ⟨b,hb,hx',hy'⟩ := h x (mem_inter.mp hx).1 y hy
  exact ⟨b,mem_filter.mpr ⟨hb,not_disjoint_iff.mpr ⟨x,(mem_inter.mp hx).2,hx'⟩⟩,hx',hy'⟩

lemma Covers.right (h : Covers P Q E U V) (a : A) :
    Covers P Q (meets Q E a) U (V ∩ Q a) := by
  intro x hx y hy
  obtain ⟨b,hb,hx',hy'⟩ := h x hx y (mem_inter.mp hy).1
  exact ⟨b,mem_filter.mpr ⟨hb,not_disjoint_iff.mpr ⟨y,(mem_inter.mp hy).2,hy'⟩⟩,hx',hy'⟩

private lemma count {L R : Finset A} (hl : L ⊆ E) (hr : R ⊆ E) :
    L.card + R.card ≤ E.card + (L ∩ R).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset hl hr)) _

private lemma majority {x : X} {y : Y} (hx : x ∈ silent P E U) (hy : y ∈ silent Q E V)
    (ha : a ∈ E) (hp : x ∈ P a) (hq : y ∈ Q a) :
    E.card < 2*(meets P E a ∩ meets Q E a).card := by
  have hl : ¬4*(meets P E a).card ≤ 3*E.card :=
    fun h => (mem_filter.mp hx).2 _ (mem_filter.mpr ⟨ha,h⟩) hp
  have hr : ¬4*(meets Q E a).card ≤ 3*E.card :=
    fun h => (mem_filter.mp hy).2 _ (mem_filter.mpr ⟨ha,h⟩) hq
  have hc := count (E := E) (L := meets P E a) (R := meets Q E a)
    (filter_subset ..) (filter_subset ..)
  omega

private lemma common (h : Mono f P Q E) {x : X} {y : Y} (ha : a ∈ E)
    (hx : x ∈ P a) (hy : y ∈ Q a) (hb : b ∈ meets P E a ∩ meets Q E a) :
    ∃ x' ∈ P b, ∃ y' ∈ Q b, f x y = f x' y' := by
  obtain ⟨x',hp,hp'⟩ := not_disjoint_iff.mp (mem_filter.mp (mem_inter.mp hb).1).2
  obtain ⟨y',hq,hq'⟩ := not_disjoint_iff.mp (mem_filter.mp (mem_inter.mp hb).2).2
  exact ⟨x',hp',y',hq',h a ha x hx y hy x' hp y' hq⟩

lemma silent_unique (h : Mono f P Q E) (hc : Covers P Q E U V) {x x' : X} {y y' : Y}
    (hx : x ∈ silent P E U) (hy : y ∈ silent Q E V)
    (hx' : x' ∈ silent P E U) (hy' : y' ∈ silent Q E V) : f x y = f x' y' := by
  obtain ⟨a,ha,hp,hq⟩ := hc _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
  obtain ⟨b,hb,hp',hq'⟩ := hc _ (mem_filter.mp hx').1 _ (mem_filter.mp hy').1
  let L := meets P E a ∩ meets Q E a
  let R := meets P E b ∩ meets Q E b
  have hl : E.card < 2*L.card := majority hx hy ha hp hq
  have hr : E.card < 2*R.card := majority hx' hy' hb hp' hq'
  have hle : L ⊆ E := inter_subset_left.trans (filter_subset ..)
  have hre : R ⊆ E := inter_subset_left.trans (filter_subset ..)
  have hh := count hle hre
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (L ∩ R).card by omega)
  obtain ⟨hj,hj'⟩ := mem_inter.mp hj
  obtain ⟨u,hu,v,hv,he⟩ := common h ha hp hq hj
  obtain ⟨u',hu',v',hv',he'⟩ := common h hb hp' hq' hj'
  exact he.trans ((h j (hle hj) _ hu _ hv _ hu' _ hv').trans he'.symm)

end LogRank.MatchingCover
