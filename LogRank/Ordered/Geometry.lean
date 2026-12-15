module
public import LogRank.Ordered.Refined
public import LogRank.OrderedAlgebraic.Intrinsic

/-! The improved logarithmic exponent for algebraic paths. -/
@[expose] public section
noncomputable section
namespace LogRank
open Ordered Finset
open scoped Classical
variable {X Y E : Type} [Fintype X] [Fintype Y] {s : ℕ → X → Y → E} {m c k t : ℕ}

namespace OrderedAlgebraic

theorem improved_sums [AddCommGroup E] [Module ℝ E]
    (ht : 0 < t) (h₀ : ∀ x y, s 0 x y = 0) (hs : VectorSteps s m c)
    (hk : Thin s t m k) (hf : LineFree s t m) :
    BobProtocol (s m) (refined (size m c) k) := by
  have hw := rules_of_steps ht hf hs le_rfl
  have hk' : Thin s t m (max 1 k) := fun x y => (hk x y).trans (le_max_right _ _)
  have hb := refined_protocol hw hs h₀ (le_max_left 1 k) (quiet_full hk')
  simpa only [refined,show max 1 k - 1 = k - 1 by omega] using hb

theorem improved_intrinsic [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (ht : 0 < t) (h₀ : ∀ x y, s 0 x y = 0) (hs : VectorSteps s m c)
    (hv : LocalVariety s t m d) :
    BobProtocol (s m) (refined (size m c) ((d+t).choose t - 1)) := by
  have hb := improved_sums ht h₀ hs (hv.thin ht) (hv.lineFree ht)
  simpa only [refined,show max 1 ((d+t).choose t - 1) - 1 = (d+t).choose t - 1 - 1 by omega]
    using hb

variable {ι : Type} [Fintype ι] {p : ℕ → X → Y → ι → ℝ}

theorem improved_lifted (ht : 0 < t) (h₀ : ∀ x y, p 0 x y = 0) (hs : VectorSteps p m c)
    (hr : ∀ x y, (table p t m x y).rank ≤ k) (hv : OnVariety p t m) :
    BobProtocol (p m) (refined (size m c) k) :=
  improved_sums ht h₀ hs (fun x y => (rank_eq p t m x y).symm.le.trans (hr x y))
    (LineFree.of_variety hv)

theorem improved_variety (ht : 0 < t) (h₀ : ∀ x y, p 0 x y = 0) (hs : VectorSteps p m c)
    (hv : OnVariety p t m) :
    BobProtocol (p m) (refined (size m c) ((Fintype.card ι + t).choose t - 1)) := by
  have hf := LineFree.of_variety hv
  have hb := improved_sums ht h₀ hs hf.thin hf
  rw [Module.finrank_pi] at hb
  simpa only [refined,show max 1 ((Fintype.card ι + t).choose t - 1) - 1 =
      (Fintype.card ι + t).choose t - 1 - 1 by omega] using hb

end OrderedAlgebraic
end LogRank
