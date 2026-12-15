module

public import LogRank.OrderedAlgebraic.Main
public import LogRank.Ordered.Induction

/-!
# Ordered sums under line-free polynomial constraints
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

theorem explicit [Fintype X] [Fintype Y] {c : ℕ}
    (ht : 0 < t) (h₀ : ∀ x y, s 0 x y = 0) (hs : VectorSteps s m c)
    (hk : Thin s t m k) (hf : LineFree s t m) :
    BobProtocol (s m) (bill (size m c) k) := by
  have hw := rules_of_steps ht hf hs le_rfl
  have hk' : Thin s t m (max 1 k) := fun x y => (hk x y).trans (le_max_right _ _)
  have hb := Ordered.protocol hw hs h₀ (le_max_left 1 k) (quiet_full hk')
  simpa only [bill,show max 1 k - 1 = k - 1 by omega] using hb

theorem algebraic_sums : AlgebraicSums :=
  ⟨8192,fun _ _ _ _ _ ht h₀ hs hk hf => explicit ht h₀ hs hk hf⟩

theorem lifted_sums : LiftedSums := lifted_sums_of_algebraic algebraic_sums

theorem variety_sums : VarietySums := variety_sums_of_algebraic algebraic_sums

#print axioms explicit
#print axioms algebraic_sums
#print axioms lifted_sums
#print axioms variety_sums

end LogRank.OrderedAlgebraic
