module
public import LogRank.SpanWalk.Convert
public import LogRank.Switching.Convex

/-! The span bound for arbitrary sets without repeated nonzero chords. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}


open Switching

theorem chords [Fintype X] [Fintype Y] [AddCommGroup E] [Module ℝ E]
    {s : ℕ → X → Y → E} (hs : VectorSteps s m c) (hn : Narrow s m q)
    (ht : Translated s m) (hl : l ≤ r) (hr : r ≤ m) :
    BobProtocol (delta s l r) (4096 * (Nat.clog 2 (2+q)+c)^3) := by
  have hq : Quiet (chordTest E) s 3 l r univ univ := by
    rintro _ _ _ _ ⟨τ,hτ⟩
    exact (by decide : ¬ (3:ℕ) ≤ 2) hτ.1
  let d := size q c
  have hd : 1 ≤ d := size_pos q c
  have hc : c ≤ d := Nat.le_add_left _ _
  have hh := (convert_anchors (two chord_pair hn hs le_rfl)
    (chord_align ht) le_rfl le_rfl hn hs le_rfl l r hl hr univ univ hq).univ
  apply hh.mono
  have h₁ := Nat.mul_le_mul (show d+1 ≤ 2*d by omega)
    (show uniformCost d c ≤ 7*d by unfold uniformCost; omega)
  have h₂ : d ≤ d^2 := Nat.le_self_pow (by decide) _
  have h₃ : pairCost d c ≤ 15*d^2 := by
    unfold pairCost
    linarith only [h₁,h₂,hc]
  have h₄ := Nat.mul_le_mul_left (102*d) (show pairCost d c + pairCost d c + d ≤ 31*d^2 by omega)
  exact h₄.trans (by change _ ≤ 4096*d^3; linarith only [Nat.zero_le (d^3)])

theorem convex_graph [Fintype X] [Fintype Y] {s : ℕ → X → Y → ℝ × ℝ}
    {m c l r : ℕ} (hs : VectorSteps s m c) (hn : Narrow s m q)
    (h : ∀ y, ∃ (S : Set ℝ) (f : ℝ → ℝ),
      (StrictConvexOn ℝ S f ∨ StrictConcaveOn ℝ S f) ∧
      ∀ x, ∃ u v : ℝ, ∀ i ≤ m, (s i x y).1 + u ∈ S ∧
        (s i x y).2 + v = f ((s i x y).1 + u))
    (hl : l ≤ r) (hr : r ≤ m) :
    BobProtocol (delta s l r) (4096 * (Nat.clog 2 (2+q) + c)^3) := by
  refine chords hs hn ?_ hl hr
  intro y
  obtain ⟨S,f,hf,hh⟩ := h y
  refine ⟨_,graph_unique hf,fun x => ?_⟩
  obtain ⟨u,v,hu⟩ := hh x
  exact ⟨(u,v),hu⟩

end LogRank.SpanWalk
