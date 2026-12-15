module

public import LogRank.Matching.Spec

/-!
# Exceptional vertices for the cubic dimension bound
-/

@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E : Type}

/-- A factor with three edges at the given vertex and degree one elsewhere. -/
def GoodAt [Fintype E] (G : Network V E) (v : V) : Prop :=
  ∃ M : Finset E, ∀ w, (M ∩ incident G w).card = if w = v then 3 else 1

def bad [Fintype V] [Fintype E] (G : Network V E) : Finset V :=
  univ.filter fun v => ¬ GoodAt G v

end LogRank.Matching
