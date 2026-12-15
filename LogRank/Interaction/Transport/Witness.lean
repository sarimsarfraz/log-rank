module

public import LogRank.Interaction.Transport.Mixture
public import LogRank.Interaction.Orbit.Joint

/-! A single matching of twists suffices for the two endpoint tests. -/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Twists
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {Q V A : Type} [Group Q] [Fintype Q] [AddCommGroup V] [Fintype V]
  (T : Twists V A) (ρ : Q →* AddMonoid.End V) (σ : Q →* Equiv.Perm A)
  (S B : Finset A) [Nonempty ↥S] [Nonempty ↥B]

theorem witness (he : ∀ g t y, σ g (T.twist t y) = T.twist (ρ g t) (σ g y))
    (hS : ∀ g a, σ g a ∈ S ↔ a ∈ S) (hB : ∀ g a, σ g a ∈ B ↔ a ∈ B)
    {x z : V}
    (hsx : TransitiveAt ρ σ S x) (hsz : TransitiveAt ρ σ S z)
    (hbx : TransitiveAt ρ σ B x) (hbz : TransitiveAt ρ σ B z)
    {a b : A} (ha : a ∈ S) (hb : b ∈ B) (h : T.twist x a = T.twist z b) :
    Transport ρ (T.mixture S) (T.mixture B) x z := by
  let μ := (uniform Q).joint fun g => T.lift (σ g a)
  have h' (g : Q) : T.twist (ρ g x) (σ g a) = T.twist (ρ g z) (σ g b) := by
    rw [← he,h,he]
  let w (t : Q × V) := t.2 + (ρ t.1 z - ρ t.1 x)
  have h₁ (y : V) (hs : TransitiveAt ρ σ S y) (f : V → V → ℝ) :
      μ.E (fun t => f (ρ t.1 y) t.2) = μ.E (fun t => (T.mixture S).E (f (ρ t.1 y))) := by
    simp only [μ,E_joint,E_const]
    exact T.factor ρ σ S hS hs ha f
  have h₂ (y : V) (ht : TransitiveAt ρ σ B y) (f : V → V → ℝ) :
      μ.E (fun t => f (ρ t.1 y) (w t)) = μ.E (fun t => (T.mixture B).E (f (ρ t.1 y))) := by
    simp only [μ,E_joint,E_const]
    refine Eq.trans ?_ (T.factor ρ σ B hB ht hb f)
    exact E_congr _ fun g _ => T.lift_translate (h' g) (f (ρ g y))
  refine Transport.of_E ρ _ _ x z μ Prod.fst Prod.snd w ?_ ?_
    (h₁ x hsx) (h₂ x hbx) (h₁ z hsz) (h₂ z hbz)
  · apply ext_E
    intro f
    simp only [E_push,μ,E_joint,E_const]
  · intro t _
    dsimp [w]
    abel

end LogRank.Interaction.Twists
