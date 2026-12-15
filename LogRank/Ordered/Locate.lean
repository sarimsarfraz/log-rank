module
public import LogRank.Ordered.Detector

/-! The interval induction and the witness required on a rectangle. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable {w : Test E} {D i j u v : ℕ}

/-- A cost bound for intervals that have no full k-tuple. -/
def Lower (w : Test E) (s : ℕ → X → Y → E) (m k D : ℕ) : Prop :=
  ∀ l r, l ≤ r → r ≤ m → ∀ S T, Quiet w s k l r S T → BobOn (delta s l r) S T D

def Outcome (w : Test E) (s : ℕ → X → Y → E) (k l r : ℕ)
    (S : Finset X) (T : Finset Y) : Prop :=
  (∃ i, Marker w s k l r i S T) ∨ Column (delta s l r) S T

def Located (w : Test E) (s : ℕ → X → Y → E) (k l r : ℕ)
    (S : Finset X) (T : Finset Y) (a : ℕ) : Prop :=
  ∃ U ⊆ S, ∃ V ⊆ T, Large S T U V a ∧ Outcome w s k l r U V

def Locate (w : Test E) (s : ℕ → X → Y → E) (m k a : ℕ) : Prop :=
  ∀ l r, l ≤ r → r ≤ m → ∀ S T, Located w s k l r S T a

lemma Marker.restrict (h : Marker w s k l r i S T) (hu : U ⊆ S) (hv : V ⊆ T) :
    Marker w s k l r i U V := by
  obtain ⟨hi,τ,hc,he⟩ := h
  exact ⟨hi,τ,hc.restrict hu hv,fun x hx y hy => he x (hu hx) y (hv hy)⟩

lemma Marker.extend (h : Marker w s k l r i S T) (hu : u ≤ l) (hv : r ≤ v) :
    Marker w s k u v i S T := by
  obtain ⟨hi,τ,hc,he⟩ := h
  have hsub : Icc l r ⊆ Icc u v := Icc_subset_Icc hu hv
  exact ⟨hsub hi,fun j => ⟨τ j,hsub (τ j).property⟩,hc,he⟩

omit [AddCommGroup E] in
lemma Quiet.restrict (h : Quiet w s k l r S T) (hu : U ⊆ S) (hv : V ⊆ T) :
    Quiet w s k l r U V := fun x hx y hy => h x (hu hx) y (hv hy)

omit [AddCommGroup E] in
lemma Quiet.interval (h : Quiet w s k l r S T) (hu : l ≤ u) (hv : v ≤ r) :
    Quiet w s k u v S T := by
  rintro x hx y hy ⟨τ,hτ⟩
  have hsub : Icc u v ⊆ Icc l r := Icc_subset_Icc hu hv
  exact h x hx y hy ⟨fun j => ⟨τ j,hsub (τ j).property⟩,hτ⟩

lemma BobOn.collect (F : X → Y → Fin k → Z) (h : ∀ i, BobOn (fun x y => F x y i) S T D) :
    BobOn F S T (k*D) := by
  induction k with
  | zero =>
    exact ⟨_,.leaf (fun _ i => Fin.elim0 i) _,fun _ _ _ _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    have ht := ih (fun x y => Fin.tail (F x y)) fun i => h i.succ
    rw [Nat.succ_mul]
    exact (((h 0).pair ht).map (fun p _ => @Fin.cons k (fun _ => Z) p.1 p.2)).congr
      (fun x _ y _ => Fin.cons_self_tail (F x y))

lemma BobOn.reverse (h : BobOn (delta s l r) S T D) : BobOn (delta s r l) S T D := by
  refine (h.map fun x _ => -x).congr ?_
  intro x _ y _
  exact neg_sub _ _

lemma Lower.record (h : Lower w s m k D) (hu : u ≤ r) (hr : r ≤ m)
    (h₁ : Quiet w s k l u S T) (h₂ : Quiet w s k u r S T) (τ : Times l r k) :
    BobOn (Ordered.record s u τ) S T (k*D) := by
  refine BobOn.collect _ fun i => ?_
  obtain ⟨hi,hj⟩ := mem_Icc.mp (τ i).property
  rcases le_total (τ i).val u with he|he
  · exact (h _ _ he (hu.trans hr) S T (h₁.interval hi le_rfl)).reverse
  · exact h _ _ he (hj.trans hr) S T (h₂.interval le_rfl hj)

end LogRank.Ordered
