module

public import LogRank.ProductSpec
public import Mathlib.GroupTheory.Nilpotent

/-!
# Subpower communication for products in nilpotent groups

The upper central series reaching the whole group at step c means
nilpotency class at most c. No primes or exponents are prescribed.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Filter Asymptotics
namespace LogRank

def NilpotentClass (c : ℕ) : GroupProperty := fun G _ =>
  Subgroup.upperCentralSeries G c = ⊤

/-- One constant works for every nilpotency class, at the displayed
extra cost depending on the class. -/
def NilpotentUniform : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (c : ℕ) (G : Type) [Group G] [Fintype G], NilpotentClass c G → ∀ f : G → Bool,
      let r := ((productMatrix f).rank : ℝ)
      ∃ k : ℕ, Protocol (fun x y => f (x * y)) k ∧
        (k : ℝ) ≤ C * (1 + 8 * Real.log r) ^ (2 * c) * r ^ ε

def NilpotentSubpower : Prop := ∀ c : ℕ, GroupSubpower (NilpotentClass c)

def NilpotentCoverSubpower : Prop := ∀ c : ℕ, GroupCoverSubpower (NilpotentClass c)

def NilpotentCoverSubpowerOn : Prop := ∀ c : ℕ, GroupCoverSubpowerOn (NilpotentClass c)

/-- For ranks tending to infinity, classes growing more slowly than
log r / log log r still allow communication below every fixed positive
power of the rank, eventually with leading constant one. -/
def NilpotentGrowing : Prop :=
  ∀ (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)]
    (f : ∀ i, G i → Bool) (c : ℕ → ℕ), (∀ i, NilpotentClass (c i) (G i)) →
    let r := fun i => ((productMatrix (f i)).rank : ℝ)
    Tendsto r atTop atTop →
    (fun i => (c i : ℝ)) =o[atTop] (fun i => Real.log (r i) / Real.log (Real.log (r i))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ k : ℕ,
      Protocol (fun x y => f i (x * y)) k ∧ (k : ℝ) ≤ r i ^ ε

end LogRank
