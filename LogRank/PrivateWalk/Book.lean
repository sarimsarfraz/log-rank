module
public import LogRank.Ordered.Basic

/-! Finite public lists of row sets realized by transcripts. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


structure Book (S : Finset X) (n : ℕ) where
  sets : Finset (Finset X)
  count : sets.card ≤ 2^n
  sub : ∀ U ∈ sets, U ⊆ S

namespace Book

def fixes (F : Book S n) (g : X → Z) : Prop :=
  ∀ x ∈ S, ∃ U ∈ F.sets, x ∈ U ∧ ∀ z ∈ U, g z = g x

def base (S : Finset X) (n : ℕ) : Book S n where
  sets := {S}
  count := by rw [card_singleton]; exact Nat.one_le_pow _ _ (by decide)
  sub U hU := by rw [mem_singleton.mp hU]

def pad (F : Book S n) : Book S (n+1) where
  sets := insert S F.sets
  count := by
    have hp : 0 < 2^n := by positivity
    have := F.count
    rw [pow_succ]
    exact (card_insert_le _ _).trans (by omega)
  sub := by
    intro U hU
    rcases mem_insert.mp hU with rfl|h
    · exact Subset.rfl
    exact F.sub U h

def combine (F : Book S n) (G : Book S m) : Book S (n+m) where
  sets := (F.sets ×ˢ G.sets).image (fun z => z.1 ∩ z.2)
  count := by
    rw [pow_add]
    exact card_image_le.trans ((card_product _ _).le.trans (Nat.mul_le_mul F.count G.count))
  sub := by
    intro U hU
    obtain ⟨⟨R,Q⟩,hq,rfl⟩ := mem_image.mp hU
    exact inter_subset_left.trans (F.sub R (mem_product.mp hq).1)

def chain (F : Book S n) (G : ∀ A : Finset X, Book A m) : Book S (n+m) where
  sets := F.sets.biUnion (fun A => (G A).sets)
  count := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _A ∈ F.sets, 2^m := sum_le_sum fun A _ => (G A).count
      _ ≤ _ := by rw [sum_const,smul_eq_mul,pow_add]; exact Nat.mul_le_mul_right _ F.count
  sub := by
    intro U hu
    obtain ⟨A,hA,hU⟩ := mem_biUnion.mp hu
    exact ((G A).sub U hU).trans (F.sub A hA)

def repeated (F : Book S n) : (k : ℕ) → Book S (n*k)
  | 0 => base S _
  | k+1 => (repeated F k).combine F

variable {F : Book S n} {G : Book S m}

lemma fixes.map {g : X → Z} (h : F.fixes g) (φ : Z → I) :
    F.fixes (fun x => φ (g x)) := by
  intro x hx
  obtain ⟨U,hU,hu,he⟩ := h x hx
  exact ⟨U,hU,hu,fun z hz => congrArg φ (he z hz)⟩

lemma fixes.pad {g : X → Z} (h : F.fixes g) : (Book.pad F).fixes g := by
  intro x hx
  obtain ⟨U,hU,hu,he⟩ := h x hx
  exact ⟨U,mem_insert_of_mem hU,hu,he⟩

lemma constant (F : Book S n) (z : Z) : (Book.pad F).fixes (fun _ => z) :=
  fun _ hx => ⟨S,mem_insert_self _ _,hx,fun _ _ => rfl⟩

lemma fixes.both {g : X → Z} {h : X → I}
    (hg : F.fixes g) (hh : G.fixes h) (φ : Z → I → E) :
    (F.combine G).fixes (fun x => φ (g x) (h x)) := by
  intro x hx
  obtain ⟨U,hU,hu,he⟩ := hg x hx
  obtain ⟨A,hA,ha,hf⟩ := hh x hx
  refine ⟨U ∩ A,mem_image.mpr ⟨(U,A),mem_product.mpr ⟨hU,hA⟩,rfl⟩,
    mem_inter.mpr ⟨hu,ha⟩,?_⟩
  intro z hz
  exact congrArg₂ φ (he z (mem_inter.mp hz).1) (hf z (mem_inter.mp hz).2)

lemma collect (g : X → Fin k → Z) (hh : ∀ i, F.fixes fun x => g x i) :
    (F.repeated k).fixes g := by
  induction k with
  | zero => exact fun _ hx => ⟨S,mem_singleton_self _,hx,fun _ _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    have ht := ih (fun x => Fin.tail (g x)) fun i => hh i.succ
    have he := ht.both (hh 0) fun t b => @Fin.cons k (fun _ => Z) b t
    simpa only [repeated,Fin.cons_self_tail] using he

end Book

end LogRank.PrivateWalk
