module
public import LogRank.MonoidHeat.Walk
public import LogRank.Heat.WeakSpec
public import LogRank.GroupEntropy.Affinity

/-!
# Short observations in an arbitrary finite commutative monoid

The definitions of weak coordinates, regularity and observation are
those used for the additive group theorem. Separation is tested against
the noisy shift distributions themselves.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Finset Real
open Heat (weak regular truncH view)
open scoped Classical

variable {M I Ω : Type} [Fintype M] [AddCommMonoid M] [Fintype Ω]
  [Fintype I] [DecidableEq I]

def Separated (η : Law M) (K : ℝ) : Prop :=
  ∀ t : ℕ, K ≤ (t:ℝ) → (t:ℝ) ≤ K^3 →
    ∃ S : Finset M, η.prob (fun a => a ∉ S) ≤ K ^ (-(5:ℝ)) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        GroupEntropy.aff (shift (p η t) a) (shift (p η t) b) ≤ exp (-log K/10)

/-- The two tuples each have product law and they have the same sum.
No hypothesis on their dependence is imposed beyond these conditions. -/
structure Coupling (η : Law M) (μ : Law Ω) (X Y : Ω → I → M) : Prop where
  left : μ.push X = η.samples I
  right : μ.push Y = η.samples I
  same : ∀ x, 0 < μ x → ∑ i, X x i = ∑ i, Y x i

def WeakBound (η : Law M) (K d : ℝ) : Prop :=
  ∀ (Ω I : Type) [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : Law Ω) (X Y : Ω → I → M) (E : Ω → Prop) (J : Finset I) (i₀ : I),
    Coupling η μ X Y →
    10000 * (Fintype.card I:ℝ)^2 * d ≤ K ^ (1/20:ℝ) →
    K ^ (-(1/100:ℝ)) ≤ μ.prob E →
    (∀ x, 0 < μ x → E x → ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)) →
    (∀ x, 0 < μ x → E x → ∀ i ∉ J, weak μ X (fun y => Y y i₀) K i x) →
    truncH (μ.condition E) (fun x => ∑ j ∈ J, X x j) (fun x => Y x i₀) (log K/10)
      ≤ 1000 * d * log (2 * (Fintype.card I:ℝ)) ∧
    truncH (μ.condition E) (view X J) (fun x => Y x i₀) (log K/10)
      ≤ 1000 * d * log (2 * (Fintype.card I:ℝ))

def ShortBound (η : Law M) (K d : ℝ) : Prop :=
  ∀ (Ω I : Type) [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : Law Ω) (X Y : Ω → I → M) (E : Ω → Prop) (J : Finset I) (i₀ : I),
    Coupling η μ X Y →
    10000 * (Fintype.card I:ℝ)^2 * d ≤ K ^ (1/20:ℝ) →
    K ^ (-(1/100:ℝ)) ≤ μ.prob E →
    (∀ x, 0 < μ x → E x → ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)) →
    (∀ x, 0 < μ x → E x → ∀ i ∉ J, weak μ X (fun y => Y y i₀) K i x) →
    truncH (μ.condition E) (fun x => ∑ j ∈ J, X x j) (fun x => Y x i₀) (log K/10)
      ≤ 1000 * d * log (2 * (↑(max 1 J.card):ℝ)) ∧
    truncH (μ.condition E) (view X J) (fun x => Y x i₀) (log K/10)
      ≤ 1000 * d * log (2 * (↑(max 1 J.card):ℝ))

end LogRank.MonoidHeat
