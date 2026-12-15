module
public import LogRank.Interaction.Orbit.Action
public import LogRank.Interaction.Hidden.Model

/-!
# Label transport for an orbit pair

A transport witness uses one uniform translating element. Each label
has a fixed marginal conditionally on either translated endpoint.
No independence of the two labels is assumed.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Heat Finset Real
open scoped Classical

variable {Q V : Type} [Group Q] [Fintype Q] [AddCommGroup V] [Fintype V]
    (ρ : Q →* AddMonoid.End V) (P R : Law V) (x z : V)

def Transport : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (g : Ω → Q) (a b : Ω → V),
    μ.push g = uniform Q ∧
    (∀ w, 0 < μ w → ρ (g w) z - ρ (g w) x = b w - a w) ∧
    (∀ w, 0 < μ w → (posterior μ (fun t => ρ (g t) x) w).push a = P) ∧
    (∀ w, 0 < μ w → (posterior μ (fun t => ρ (g t) x) w).push b = R) ∧
    (∀ w, 0 < μ w → (posterior μ (fun t => ρ (g t) z) w).push a = P) ∧
    (∀ w, 0 < μ w → (posterior μ (fun t => ρ (g t) z) w).push b = R)

end LogRank.Interaction
