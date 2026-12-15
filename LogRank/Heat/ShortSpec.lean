module
public import LogRank.Heat.WeakSpec

/-!
# Short observations on an arbitrary coupling
The entropy budget depends on the number of observed coordinates.
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

def ShortBound (η : Law G) (K d : ℝ) : Prop :=
  ∀ (Ω I : Type) [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : Law Ω) (X Y : Ω → I → G) (E : Ω → Prop) (J : Finset I) (i₀ : I),
    Coupling η μ X Y →
    10000 * (Fintype.card I:ℝ)^2 * d ≤ K ^ (1/20:ℝ) →
    K ^ (-(1/100:ℝ)) ≤ μ.prob E →
    (∀ x, 0 < μ x → E x → ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)) →
    (∀ x, 0 < μ x → E x → ∀ i ∉ J, weak μ X (fun y => Y y i₀) K i x) →
    truncH (μ.condition E) (fun x => ∑ j ∈ J, X x j) (fun x => Y x i₀) (log K/10)
      ≤ 1000 * d * log (2 * (↑(max 1 J.card):ℝ)) ∧
    truncH (μ.condition E) (view X J) (fun x => Y x i₀) (log K/10)
      ≤ 1000 * d * log (2 * (↑(max 1 J.card):ℝ))

end LogRank.Heat

