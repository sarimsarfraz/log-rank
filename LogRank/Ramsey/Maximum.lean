module

public import LogRank.Ramsey.Homogeneous
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin

/-! An extremal pair argument replacing the word and shuffle step of the draft.

Give each edge its binary incidence vector, with a fixed lexicographic order.
For each set of copies record just the color of the largest edge touching
exactly those copies, or the empty set if none exists. Ramsey homogeneity
ensures that two edges of maximum support can be placed on disjoint sets
of copies. Maximize their combined incidence vector. Every repartition
then has two edges of maximum support, individually optimal on their own
supports, since changing either to a better edge would increase that vector. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Ramsey

section Order

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Incidence vectors distinguish edges and add on disjoint unions. -/
def score (e : Finset V) : Lex (Fin (Fintype.card V) → ℕ) :=
  toLex fun i => if (Fintype.equivFin V).symm i ∈ e then 1 else 0

lemma score_injective : Function.Injective (score (V := V)) := by
  intro e f h
  ext v
  have hv := congrFun (toLex.injective h) (Fintype.equivFin V v)
  by_cases he : v ∈ e <;> by_cases hf : v ∈ f <;> simp [he, hf] at hv ⊢

lemma score_union {e f : Finset V} (h : Disjoint e f) :
    score (e ∪ f) = score e + score f := by
  unfold score
  rw [← toLex_add]
  apply congrArg toLex
  funext i
  by_cases he : (Fintype.equivFin V).symm i ∈ e
  · simp [he, disjoint_left.mp h he]
  · simp [he]

end Order

variable {X Y C : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {E : Finset (Finset (X × Y))} {T : Finset X} {e f : Finset (X × Y)} {m k : ℕ}

/-- The set of copies touched by an edge. -/
def touch (e : Finset (X × Y)) : Finset X := e.image Prod.fst

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
lemma disjoint_of_touch (h : Disjoint (touch e) (touch f)) : Disjoint e f := by
  rw [disjoint_left]
  exact fun _ he hf => disjoint_left.mp h (mem_image_of_mem _ he) (mem_image_of_mem _ hf)

def Best (E : Finset (Finset (X × Y))) (e : Finset (X × Y)) : Prop :=
  e ∈ E ∧ ∀ f ∈ E, touch f = touch e → score f ≤ score e

lemma Best.unique (he : Best E e) (hf : Best E f) (h : touch e = touch f) : e = f :=
  score_injective (le_antisymm (hf.2 _ he.1 h) (he.2 _ hf.1 h.symm))

lemma exists_best (he : e ∈ E) : ∃ a, Best E a ∧ touch a = touch e := by
  let F := E.filter fun a => touch a = touch e
  have hn : F.Nonempty := ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image F score hn
  obtain ⟨haE, hat⟩ := mem_filter.mp ha
  exact ⟨a, ⟨haE, fun b hb h => hmax _ (mem_filter.mpr ⟨hb, h.trans hat⟩)⟩, hat⟩

/-- Empty if the support cannot occur, a singleton otherwise. -/
def palette (E : Finset (Finset (X × Y))) (c : Finset (X × Y) → C) (s : Finset X) : Set C :=
  {a | ∃ e, Best E e ∧ touch e = s ∧ c e = a}

lemma match_color {c : Finset (X × Y) → C}
    (hh : Homogeneous (palette E c) T) (he : Best E e) (hf : Best E f)
    (het : touch e ⊆ T) (hft : touch f ⊆ T)
    (hcard : (touch e).card = (touch f).card) : c e = c f := by
  have h : c e ∈ palette E c (touch e) := ⟨e, he, rfl, rfl⟩
  rw [hh _ het _ hft hcard] at h
  obtain ⟨g, hg, ht, hcg⟩ := h
  exact hcg.symm.trans (congrArg c (hg.unique hf ht))

/-- Pairs whose combined support is twice the maximum possible support. -/
def Covers (T : Finset X) (m : ℕ) (e f : Finset (X × Y)) : Prop :=
  touch e ∪ touch f ⊆ T ∧ (touch e ∪ touch f).card = 2 * m

omit [Fintype X] [Fintype Y] in
lemma Covers.repartition {a b : Finset (X × Y)} (h : Covers T m e f) (hu : a ∪ b = e ∪ f) :
    Covers T m a b := by
  have ht : touch a ∪ touch b = touch e ∪ touch f := by
    unfold touch
    rw [← image_union, ← image_union, hu]
  unfold Covers
  rw [ht]
  exact h

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
lemma Covers.full (h : Covers T m e f) (he : (touch e).card ≤ m)
    (hf : (touch f).card ≤ m) :
    (touch e).card = m ∧ (touch f).card = m ∧ Disjoint e f := by
  have hlo := h.2
  have hhi := card_union_le (touch e) (touch f)
  refine ⟨by omega, by omega, disjoint_of_touch ?_⟩
  rw [← card_union_eq_card_add_card]
  omega

lemma exists_cover {c : Finset (X × Y) → C}
    (hh : Homogeneous (palette E c) T) (he : e ∈ E)
    (het : touch e ⊆ T) (hsize : 2 * (touch e).card ≤ T.card) :
    ∃ f ∈ E, Covers T (touch e).card e f := by
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq
    (show (touch e).card ≤ (T \ touch e).card by rw [card_sdiff_of_subset het]; omega)
  have hst : s ⊆ T := hs.trans sdiff_subset
  obtain ⟨a, ha, hat⟩ := exists_best he
  have hac : c a ∈ palette E c (touch e) := ⟨a, ha, hat, rfl⟩
  rw [hh _ het _ hst hcard.symm] at hac
  obtain ⟨f, hf, hfs, _⟩ := hac
  refine ⟨f, hf.1, ?_⟩
  unfold Covers
  rw [hfs]
  exact ⟨union_subset het hst, by
    rw [card_union_of_disjoint (disjoint_of_subset_right hs disjoint_sdiff), hcard, two_mul]⟩

/-- Maximality of the combined score forces each edge separately to be
the best on its own support. -/
lemma best_pair (he : e ∈ E) (hf : f ∈ E) (h : Covers T m e f)
    (hmax : ∀ a ∈ E, ∀ b ∈ E, Covers T m a b → score a + score b ≤ score e + score f) :
    Best E e ∧ Best E f := by
  refine ⟨⟨he, ?_⟩, ⟨hf, ?_⟩⟩
  · intro a ha ht
    apply (add_le_add_iff_right (score f)).mp
    exact hmax a ha f hf (by unfold Covers; rw [ht]; exact h)
  · intro b hb ht
    apply (add_le_add_iff_left (score e)).mp
    exact hmax e he b hb (by unfold Covers; rw [ht]; exact h)

/-- Find a pair for which no repartition can change the colors. This
combinatorial statement needs no algebra on the colors. -/
theorem rigid_pair {c : Finset (X × Y) → C}
    (hh : Homogeneous (palette E c) T) (hT : 2 * k ≤ T.card)
    (hlen : ∀ e ∈ E, (touch e).card ≤ k) (hstart : ∃ e ∈ E, touch e ⊆ T) :
    ∃ e ∈ E, ∃ f ∈ E, Disjoint e f ∧
      ∀ a ∈ E, ∀ b ∈ E, a ∪ b = e ∪ f → c e = c a ∧ c f = c b := by
  let F := E.filter fun e => touch e ⊆ T
  have hn : F.Nonempty := by
    obtain ⟨e, he, het⟩ := hstart
    exact ⟨e, mem_filter.mpr ⟨he, het⟩⟩
  obtain ⟨e₀, he₀, hmax₀⟩ := exists_max_image F (fun e => (touch e).card) hn
  let m := (touch e₀).card
  have hm : ∀ e ∈ E, touch e ⊆ T → (touch e).card ≤ m :=
    fun e he het => hmax₀ e (mem_filter.mpr ⟨he, het⟩)
  obtain ⟨he₀E, he₀t⟩ := mem_filter.mp he₀
  obtain ⟨f₀, hf₀E, hc₀⟩ := exists_cover hh he₀E he₀t
    (le_trans (Nat.mul_le_mul_left _ (hlen _ he₀E)) hT)
  let P := (E ×ˢ E).filter fun p => Covers T m p.1 p.2
  have hP : P.Nonempty :=
    ⟨(e₀, f₀), mem_filter.mpr ⟨mem_product.mpr ⟨he₀E, hf₀E⟩, hc₀⟩⟩
  obtain ⟨⟨e, f⟩, hef, hmax⟩ := exists_max_image P (fun p => score p.1 + score p.2) hP
  obtain ⟨hem, hc⟩ := mem_filter.mp hef
  obtain ⟨he, hf⟩ := mem_product.mp hem
  have hpair : ∀ a ∈ E, ∀ b ∈ E, Covers T m a b → score a + score b ≤ score e + score f :=
    fun a ha b hb hab => hmax (a, b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩)
  have hw : Covers T m e f := hc
  obtain ⟨het, hft⟩ := union_subset_iff.mp hw.1
  obtain ⟨hle, hlf, hd⟩ := hw.full (hm e he het) (hm f hf hft)
  obtain ⟨hbe, hbf⟩ := best_pair he hf hw hpair
  refine ⟨e, he, f, hf, hd, ?_⟩
  intro a ha b hb hu
  have hw' := hw.repartition hu
  obtain ⟨hat, hbt⟩ := union_subset_iff.mp hw'.1
  obtain ⟨hla, hlb, hd'⟩ := hw'.full (hm a ha hat) (hm b hb hbt)
  have hs : score a + score b = score e + score f := by
    rw [← score_union hd', ← score_union hd, hu]
  obtain ⟨hba, hbb⟩ := best_pair ha hb hw'
    (fun x hx y hy hxy => (hpair x hx y hy hxy).trans_eq hs.symm)
  exact ⟨match_color hh hbe hba het hat (hle.trans hla.symm),
    match_color hh hbf hbb hft hbt (hlf.trans hlb.symm)⟩

end LogRank.Ramsey
