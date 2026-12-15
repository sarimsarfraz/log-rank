module
public import LogRank.PrivateWalk.Main
public import LogRank.Switching.Convex

/-! Quadratic cost for privately addressed intervals on a unique-chord set. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


open Switching

lemma chord_polynomial (E : Type) [AddCommGroup E] [Module ℝ E] :
    PolynomialTest (chordTest E) := by
  intro k hk
  refine ⟨0,Nat.zero_le _,fun z => ⟨fun h => False.elim (by have := h.1; omega),?_⟩⟩
  rintro ⟨p,hp⟩
  exfalso
  apply hp
  have h : (⟨0,by omega⟩ : Fin k) ≠ ⟨1,by omega⟩ := by simp
  exact Matrix.det_zero_of_column_eq h (fun i => by simp [evaluated])

theorem chords [Fintype X] [Fintype Y] [AddCommGroup E] [Module ℝ E]
    {s : ℕ → X → Y → E} (hs : PrivateSteps s m c)
    (ht : Translated s m) (u v : Y → Fin (m+1)) (hle : ∀ y, u y ≤ v y) :
    BobProtocol (fun x y => delta s (u y) (v y) x y) (budget c 2) := by
  have hw := solve (chord_rules ht) (chord_polynomial E) hs (by decide : 1 ≤ 2) le_rfl
  apply BobOn.univ
  apply hw.read u v (fun y _ => hle y)
  rintro _ _ _ _ _ _ ⟨τ,hτ⟩
  exact (by decide : ¬ (3:ℕ) ≤ 2) hτ.1

theorem convex_graph [Fintype X] [Fintype Y] {s : ℕ → X → Y → ℝ × ℝ}
    (hs : PrivateSteps s m c)
    (h : ∀ y, ∃ (S : Set ℝ) (f : ℝ → ℝ),
      (StrictConvexOn ℝ S f ∨ StrictConcaveOn ℝ S f) ∧
      ∀ x, ∃ u v : ℝ, ∀ i ≤ m, (s i x y).1 + u ∈ S ∧
        (s i x y).2 + v = f ((s i x y).1 + u))
    (u v : Y → Fin (m+1)) (hle : ∀ y, u y ≤ v y) :
    BobProtocol (fun x y => delta s (u y) (v y) x y) (budget c 2) := by
  refine chords hs ?_ u v hle
  intro y
  obtain ⟨S,f,hf,hh⟩ := h y
  refine ⟨_,graph_unique hf,fun x => ?_⟩
  obtain ⟨a,b,hu⟩ := hh x
  exact ⟨(a,b),hu⟩

end LogRank.PrivateWalk
