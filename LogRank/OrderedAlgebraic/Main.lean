module

public import LogRank.OrderedAlgebraic.Alignment
public import LogRank.OrderedAlgebraic.Characterization
public import LogRank.OrderedAlgebraic.Variety
public import LogRank.Ordered.Detector

/-!
# The full witness hypotheses and conventional coordinate consequences
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

theorem rules_of_steps [Fintype X] [Fintype Y] {c d : ℕ}
    (ht : 0 < t) (hf : LineFree s t m) (hs : VectorSteps s m c)
    (hd : size m c ≤ d) : Rules (w t) s m d :=
  rules ht hf ((polynomial t).detects hs hd shift)

theorem all_quiet (h : Thin s t m k) :
    ∀ l r, l ≤ r → r ≤ m → ∀ S T, Quiet (w t) s (k+1) l r S T :=
  fun _ _ _ hr S T => quiet h hr S T

theorem quiet_full [Fintype X] [Fintype Y] (h : Thin s t m k) :
    Quiet (w t) s (k+1) 0 m univ univ := quiet h le_rfl _ _

theorem coordinate_sums (h : AlgebraicSums) : LiftedSums ∧ VarietySums :=
  ⟨lifted_sums_of_algebraic h,variety_sums_of_algebraic h⟩

#print axioms rules_of_steps
#print axioms all_quiet
#print axioms coordinate_sums

end LogRank.OrderedAlgebraic
