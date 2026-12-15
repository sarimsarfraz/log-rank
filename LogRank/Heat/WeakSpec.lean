module
public import LogRank.Heat.Posterior

/-!
# A uniform entropy estimate after deleting weak inputs

Weakness is always tested in the original coupling. The final entropies
are evaluated in the conditional law on E.
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I Ω : Type} [Fintype G] [AddCommGroup G] [Fintype Ω]
  [Fintype I] [DecidableEq I]

/-- The two tuples each have product law and they have the same sum.
No hypothesis on their dependence is imposed beyond these conditions. -/
structure Coupling (η : Law G) (μ : Law Ω) (X Y : Ω → I → G) : Prop where
  left : μ.push X = η.samples I
  right : μ.push Y = η.samples I
  same : ∀ x, 0 < μ x → ∑ i, X x i = ∑ i, Y x i

/-- The tuple restricted to a specified set of positions. -/
def view (X : Ω → I → G) (J : Finset I) (x : Ω) : J → G := fun j => X x j

/-- The conditional mass of the realized value exceeds the threshold
after omitting precisely position i. -/
def weak (μ : Law Ω) (X : Ω → I → G) (A : Ω → G) (K : ℝ) (i : I) (x : Ω) : Prop :=
  K ^ (-(1/50:ℝ)) ≤ (posterior μ (view X (univ.erase i)) x).push A (A x)

def regular (η : Law G) (K d : ℝ) (a : G) : Prop := K ^ (-2*d) ≤ η a

def WeakBound (η : Law G) (K d : ℝ) : Prop :=
  ∀ (Ω I : Type) [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : Law Ω) (X Y : Ω → I → G) (E : Ω → Prop) (J : Finset I) (i₀ : I),
    Coupling η μ X Y →
    10000 * (Fintype.card I:ℝ)^2 * d ≤ K ^ (1/20:ℝ) →
    K ^ (-(1/100:ℝ)) ≤ μ.prob E →
    (∀ x, 0 < μ x → E x → ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)) →
    (∀ x, 0 < μ x → E x → ∀ i ∉ J, weak μ X (fun y => Y y i₀) K i x) →
    truncH (μ.condition E) (fun x => ∑ j ∈ J, X x j) (fun x => Y x i₀) (log K/10)
      ≤ 1000 * d * log (2 * (Fintype.card I:ℝ)) ∧
    truncH (μ.condition E) (view X J) (fun x => Y x i₀) (log K/10)
      ≤ 1000 * d * log (2 * (Fintype.card I:ℝ))

end LogRank.Heat
