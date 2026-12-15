module
public import LogRank.OrderedSphere.Protocol
public import LogRank.Ordered.Refined

/-!
# A second cost bound for cospherical paths

For fixed affine dimension the logarithmic exponent is twice the
dimension plus one. The bound with three times the dimension remains
available independently.
-/
@[expose] public section
noncomputable section
namespace LogRank.Ordered.Sphere
open Finset
open scoped Classical RealInnerProductSpace

variable {X Y : Type}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype X] [Fintype Y] {s : ℕ → X → Y → E} {m c k l r : ℕ}

theorem fine_displacement (hs : VectorSteps s m c) (hc : Cospherical s m)
    (hl : LowDim s m k) (hlr : l ≤ r) (hr : r ≤ m) :
    BobProtocol (delta s l r) (refined (size m c) k) := by
  have hh : LowDim s m (max k 1) := fun x y => (hl x y).trans_le (le_max_left _ _)
  have ht := improved (rules_of_steps hc hs le_rfl) hs le_rfl (le_max_right k 1)
    l r hlr hr univ univ ((quiet hh).interval (Nat.zero_le _) hr)
  have he : max k 1 - 1 = k - 1 := by omega
  simpa only [refined,he] using ht.univ

theorem fine (h₀ : ∀ x y, s 0 x y = 0) (hs : VectorSteps s m c)
    (hc : Cospherical s m) (hl : LowDim s m k) :
    BobProtocol (s m) ((8192 * (Nat.clog 2 (2+m)+c)^2)^(k-1) *
      (k-1).factorial * (Nat.clog 2 (2+m)+c)) := by
  have ht := fine_displacement hs hc hl (Nat.zero_le m) le_rfl
  have he : delta s 0 m = s m := by funext x y; simp [delta,h₀]
  rwa [he] at ht

theorem fine_fixed_dimension [FiniteDimensional ℝ E]
    (h₀ : ∀ x y, s 0 x y = 0) (hs : VectorSteps s m c) (hc : Cospherical s m) :
    BobProtocol (s m) ((8192 * (Nat.clog 2 (2+m)+c)^2)^(Module.finrank ℝ E) *
      (Module.finrank ℝ E).factorial * (Nat.clog 2 (2+m)+c)) :=
  fine h₀ hs hc (ambient s m)

end LogRank.Ordered.Sphere
