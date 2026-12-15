module
public import LogRank.PrivateWalk.Main
public import LogRank.OrderedSphere.Main
public import LogRank.OrderedAlgebraic.Intrinsic

/-! Geometric path constraints with cost independent of the length. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}


variable [Fintype X] [Fintype Y] {s : ℕ → X → Y → E}

section Sphere
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Ordered.Sphere

theorem cospherical (hs : PrivateSteps s m c)
    (h₀ : ∀ x y, s 0 x y = 0) (hc : Cospherical s m) (hl : LowDim s m k) :
    BobProtocol (s m) (budget c k) := by
  have hh : LowDim s m (max 1 k) := fun x y => (hl x y).trans_le (le_max_right _ _)
  have hw := rules_of_steps hc hs.public_steps (le_max_left (size m c) (max 1 k))
  have he := endpoint hw (polynomial E) hs (le_max_left 1 k) (le_max_right _ _) h₀ (quiet hh)
  rwa [budget_max] at he

theorem sphere (hs : PrivateSteps s m c) [FiniteDimensional ℝ E]
    (h₀ : ∀ x y, s 0 x y = 0) (hc : Cospherical s m) :
    BobProtocol (s m) (budget c (Module.finrank ℝ E+1)) :=
  cospherical hs h₀ hc (ambient s m)

end Sphere

section Algebraic

open OrderedAlgebraic
variable [AddCommGroup E] [Module ℝ E]

theorem algebraic (ht : 0 < t) (h₀ : ∀ x y, s 0 x y = 0) (hs : PrivateSteps s m c)
    (hk : Thin s t m k) (hf : LineFree s t m) :
    BobProtocol (s m) (budget c k) := by
  have hw := rules_of_steps ht hf hs.public_steps (le_max_left (size m c) (max 1 k))
  have hk' : Thin s t m (max 1 k) := fun x y => (hk x y).trans (le_max_right _ _)
  have he := endpoint hw (polynomial t) hs (le_max_left 1 k)
    (le_max_right _ _) h₀ (quiet_full hk')
  rwa [budget_max] at he

theorem intrinsic (ht : 0 < t) (h₀ : ∀ x y, s 0 x y = 0) (hs : PrivateSteps s m c)
    (hv : LocalVariety s t m d) :
    BobProtocol (s m) (budget c ((d+t).choose t - 1)) := by
  have he := algebraic ht h₀ hs (hv.thin ht) (hv.lineFree ht)
  rwa [budget_max] at he

variable {ι : Type} [Fintype ι] {p : ℕ → X → Y → ι → ℝ}

theorem lifted (ht : 0 < t) (h₀ : ∀ x y, p 0 x y = 0) (hs : PrivateSteps p m c)
    (hr : ∀ x y, (table p t m x y).rank ≤ k) (hv : OnVariety p t m) :
    BobProtocol (p m) (budget c k) :=
  algebraic ht h₀ hs (fun x y => (rank_eq p t m x y).symm.le.trans (hr x y))
    (LineFree.of_variety hv)

theorem variety (ht : 0 < t) (h₀ : ∀ x y, p 0 x y = 0) (hs : PrivateSteps p m c)
    (hv : OnVariety p t m) :
    BobProtocol (p m) (budget c ((Fintype.card ι + t).choose t - 1)) := by
  have hf := LineFree.of_variety hv
  have he := algebraic ht h₀ hs hf.thin hf
  rwa [Module.finrank_pi,budget_max] at he

end Algebraic

end LogRank.PrivateWalk

