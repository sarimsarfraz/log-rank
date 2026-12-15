module
public import LogRank.SpanWalk.Main
public import LogRank.OrderedSphere.Main
public import LogRank.OrderedAlgebraic.Intrinsic

/-! Geometric path constraints with cost independent of the length. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}


variable [Fintype X] [Fintype Y] {s : ℕ → X → Y → E}

section Sphere
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Ordered.Sphere

theorem cospherical (hs : VectorSteps s m c) (hn : Narrow s m q)
    (h₀ : ∀ x y, s 0 x y = 0) (hc : Cospherical s m) (hl : LowDim s m k) :
    BobProtocol (s m) (budget q c k) := by
  have hh : LowDim s m (max 1 k) := fun x y => (hl x y).trans_le (le_max_right _ _)
  have hw := rules_of_steps hc hs (le_max_left (size m c) (max 1 k))
  have he := endpoint hw (polynomial E) hn hs (le_max_left 1 k) (le_max_right _ _) h₀ (quiet hh)
  rwa [budget_max] at he

theorem sphere (hs : VectorSteps s m c) [FiniteDimensional ℝ E]
    (h₀ : ∀ x y, s 0 x y = 0) (hc : Cospherical s m) :
    BobProtocol (s m) (budget (width s m) c (Module.finrank ℝ E+1)) :=
  cospherical hs (narrow s m) h₀ hc (ambient s m)

end Sphere

section Algebraic

open OrderedAlgebraic
variable [AddCommGroup E] [Module ℝ E]

theorem algebraic (ht : 0 < t) (h₀ : ∀ x y, s 0 x y = 0) (hs : VectorSteps s m c)
    (hn : Narrow s m q) (hk : Thin s t m k) (hf : LineFree s t m) :
    BobProtocol (s m) (budget q c k) := by
  have hw := rules_of_steps ht hf hs (le_max_left (size m c) (max 1 k))
  have hk' : Thin s t m (max 1 k) := fun x y => (hk x y).trans (le_max_right _ _)
  have he := endpoint hw (polynomial t) hn hs (le_max_left 1 k)
    (le_max_right _ _) h₀ (quiet_full hk')
  rwa [budget_max] at he

theorem intrinsic (ht : 0 < t) (h₀ : ∀ x y, s 0 x y = 0) (hs : VectorSteps s m c)
    (hn : Narrow s m q) (hv : LocalVariety s t m d) :
    BobProtocol (s m) (budget q c ((d+t).choose t - 1)) := by
  have he := algebraic ht h₀ hs hn (hv.thin ht) (hv.lineFree ht)
  rwa [budget_max] at he

variable {ι : Type} [Fintype ι] {p : ℕ → X → Y → ι → ℝ}

theorem lifted (ht : 0 < t) (h₀ : ∀ x y, p 0 x y = 0) (hs : VectorSteps p m c)
    (hn : Narrow p m q) (hr : ∀ x y, (table p t m x y).rank ≤ k) (hv : OnVariety p t m) :
    BobProtocol (p m) (budget q c k) :=
  algebraic ht h₀ hs hn (fun x y => (rank_eq p t m x y).symm.le.trans (hr x y))
    (LineFree.of_variety hv)

theorem variety (ht : 0 < t) (h₀ : ∀ x y, p 0 x y = 0) (hs : VectorSteps p m c)
    (hn : Narrow p m q) (hv : OnVariety p t m) :
    BobProtocol (p m) (budget q c ((Fintype.card ι + t).choose t - 1)) := by
  have hf := LineFree.of_variety hv
  have he := algebraic ht h₀ hs hn hf.thin hf
  rwa [Module.finrank_pi,budget_max] at he

end Algebraic

end LogRank.SpanWalk
