module
public import LogRank.PPTMulti.Iteration
public import LogRank.PPTLayers.Main

/-! Simultaneous approximation by repeated products, preserving all single-site marginals. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Multi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample Mirror

/-- A single finite mixture for all fully PPT tests and all original
one-site marginal constraints. Group lengths can be different. -/
theorem approximation : Approximation 32 := by
  intro A X B R S _ _ _ _ _ _ _ _ _ G hs e
  let ε := 32 * √(budget A B R * fraction R S)
  suffices hex : ∀ n : ℕ, ∃ (U : X → Type) (_ : ∀ j, Fintype (U j))
      (_ : ∀ j, DecidableEq (U j)) (H : State (System A (Flagged B) U)) (f : Picks R U),
      (∀ j, n ≤ Fintype.card (U j)) ∧ Symmetric H ∧ Close (marginal G e).A (output H f) ε by
    obtain ⟨M,hM,hm⟩ := Sites.limit_any (closed_flags (marginal G e).A ε) hex
    have hp := Sites.remove_powers hM
    have hd := Sites.separable_density hp
    exact ⟨⟨Sites.remove M,hd.1,hd.2⟩,hp,hm⟩
  intro n
  obtain ⟨U,hu,du,H,f,hl,ht,hc⟩ := extend (Sites.initialize_symm hs) e n
  have h : output (Sites.initialize G) e = (marginal G e).A := by
    rw [output,Sites.initialize_marginal,Sites.initialize_inverse]
  rw [h] at hc
  exact ⟨U,hu,du,H,f,fun j => (Nat.le_add_left n _).trans (hl j),ht,hc⟩

end LogRank.PPT.Multi
