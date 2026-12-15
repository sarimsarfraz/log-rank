module
public import LogRank.OrderedSphere.Main
public import LogRank.Ordered.Induction

/-!
# Cospherical displacement protocols

The starting point may be arbitrary when only the displacement
is requested. The bound is uniform in the center, radius and
ambient dimension.
-/
@[expose] public section
noncomputable section
namespace LogRank.Ordered.Sphere
open Finset
open scoped Classical RealInnerProductSpace

variable {X Y : Type}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype X] [Fintype Y] {s : ℕ → X → Y → E} {m c k l r : ℕ}

theorem displacement (hs : VectorSteps s m c) (hc : Cospherical s m)
    (hl : LowDim s m k) (hlr : l ≤ r) (hr : r ≤ m) :
    BobProtocol (delta s l r) ((8192 * (Nat.clog 2 (2+m)+c)^3)^(k-1)) := by
  have hh : LowDim s m (max k 1) := fun x y => (hl x y).trans_le (le_max_left _ _)
  have hu := solution (rules_of_steps hc hs le_rfl) hs le_rfl (le_max_right k 1)
    l r hlr hr univ univ ((quiet hh).interval (Nat.zero_le _) hr)
  have he : max k 1 - 1 = k - 1 := by omega
  simpa only [bill,size,he] using hu.univ

theorem explicit (h₀ : ∀ x y, s 0 x y = 0) (hs : VectorSteps s m c)
    (hc : Cospherical s m) (hl : LowDim s m k) :
    BobProtocol (s m) ((8192 * (Nat.clog 2 (2+m)+c)^3)^(k-1)) := by
  have hh : LowDim s m (max k 1) := fun x y => (hl x y).trans_le (le_max_left _ _)
  have ht := Ordered.protocol (rules_of_steps hc hs le_rfl) hs h₀ (le_max_right k 1) (quiet hh)
  have he : max k 1 - 1 = k - 1 := by omega
  simpa only [bill,size,he] using ht

theorem sphere_sums : SphereSums := ⟨8192,fun _ _ _ _ => explicit⟩

theorem fixed_dimension [FiniteDimensional ℝ E] (h₀ : ∀ x y, s 0 x y = 0)
    (hs : VectorSteps s m c) (hc : Cospherical s m) :
    BobProtocol (s m) ((8192 * (Nat.clog 2 (2+m)+c)^3)^(Module.finrank ℝ E)) :=
  explicit h₀ hs hc (ambient s m)

end LogRank.Ordered.Sphere
