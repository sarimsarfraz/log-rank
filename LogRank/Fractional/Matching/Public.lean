module
public import LogRank.Products.Protocol
public import LogRank.Fractional.Domain.Cosets

/-!
# Protocols on public rectangles

The continuation of a transcript need only agree with the original
function on the rectangle of inputs compatible with that transcript.
The players keep their original input types throughout.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset
open scoped Classical

variable {X Y I : Type} {n m : ℕ} {A A' : Finset X} {B B' : Finset Y} {f : X → Y → Bool}

def On (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (n : ℕ) : Prop :=
  ∃ g, Protocol g n ∧ ∀ x ∈ A, ∀ y ∈ B, g x y = f x y

namespace On

lemma mono (h : On f A B n) (hn : n ≤ m) : On f A B m := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg.mono hn,he⟩

lemma restrict (h : On f A B n) (ha : A' ⊆ A) (hb : B' ⊆ B) : On f A' B' n := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg,fun x hx y hy => he x (ha hx) y (hb hy)⟩

lemma flip (h : On f A B n) : On (fun y x => f x y) B A n := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨_,hg.flip,fun y hy x hx => he x hx y hy⟩

lemma protocol (h : On f A B n) :
    Protocol (fun x : A => fun y : B => f x.val y.val) n := by
  obtain ⟨g,hg,he⟩ := h
  have he' (x : A) (y : B) := he _ x.property _ y.property
  simpa only [he'] using hg.precomp (fun x : A => x.val) (fun y : B => y.val)

lemma alice [Fintype I] [DecidableEq I] (i : X → I)
    (h : ∀ j, On f (A.filter fun x => i x = j) B n) :
    On f A B (n + Nat.clog 2 (Fintype.card I)) := by
  choose g hg he using h
  let e := Fintype.equivFin I
  have hp := Protocol.select (fun x => e (i x)) (fun j => g (e.symm j)) (fun j => hg _)
  refine ⟨_,hp,fun x hx y hy => ?_⟩
  rw [e.symm_apply_apply]
  exact he _ _ (mem_filter.mpr ⟨hx,rfl⟩) _ hy

lemma bob [Fintype I] [DecidableEq I] (i : Y → I)
    (h : ∀ j, On f A (B.filter fun y => i y = j) n) :
    On f A B (n + Nat.clog 2 (Fintype.card I)) :=
  (alice i (fun j => (h j).flip)).flip

lemma test (P : Y → Prop) [DecidablePred P]
    (ht : On f A (B.filter P) n) (hf : On f A (B.filter fun y => ¬P y) n) :
    On f A B (n + 1) := by
  obtain ⟨g,hg,he⟩ := ht
  obtain ⟨k,hk,hk'⟩ := hf
  refine ⟨_,Protocol.bob (fun y => decide (P y)) (fun b => if b then g else k)
    n (by intro b; cases b <;> simp [hg,hk]),fun x hx y hy => ?_⟩
  by_cases h : P y
  · simpa [h] using he x hx y (mem_filter.mpr ⟨hy,h⟩)
  simpa [h] using hk' x hx y (mem_filter.mpr ⟨hy,h⟩)

lemma split_cosets {G : Type} [Group G] [Fintype G] (K : Subgroup G)
    (u : X → G) (v : Y → G) (z : G)
    (h : ∀ q r : G ⧸ K,
      On f (A.filter fun x => Cosets.key K (u x*q.out) = r)
        (B.filter fun y => Cosets.key K (v y*z⁻¹) = q) n) :
    On f A B (n + 2 * Nat.clog 2 K.index) := by
  rw [two_mul,← Nat.add_assoc,← Cosets.card_key K]
  refine bob (fun y => Cosets.key K (v y*z⁻¹)) (fun q => ?_)
  exact alice (fun x => Cosets.key K (u x*q.out)) (h q)

end On
end LogRank.Fractional
