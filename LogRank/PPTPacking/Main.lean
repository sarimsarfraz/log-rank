module
public import LogRank.PPTPacking.Xor

/-!
# Rank-sized interpolation criteria and the binary Fourier specialization
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y : Type} [Fintype X] [Fintype Y] {γ : ℝ}

/-- A column basis exists for every real encoding, including a zero-rank
table. It suffices that one such basis admit interpolation. -/
theorem rank_protocol (g : Bool → ℝ) (hg : Function.Injective g) (f : X → Y → Bool)
    (hγ : 0 < γ) :
    let r := (Matrix.of fun x y => g (f x y)).rank
    (∃ S : Finset Y, S.card = r ∧ Distinguishes f (fun i : ↥S => i.val)) ∧
    ((∃ S : Finset Y, S.card = r ∧ Distinguishes f (fun i : ↥S => i.val) ∧
        Interpolates (mark f (fun i : ↥S => i.val)) γ) →
      (∃ k : ℕ, Sim.Sends f k ∧ Protocol f (k+1) ∧ ((k+1:ℕ):ℝ) ≤ bitCost r γ) ∧
        JointRectangle f (bitCost r γ)) := by
  intro r
  refine ⟨sample g hg f,?_⟩
  rintro ⟨S,hs,hd,ht⟩
  have h := protocol_of_interpolation hd hγ ht
  rw [Fintype.card_coe,hs] at h
  exact h

end LogRank.PPT.Packing

#print axioms LogRank.PPT.Packing.packing
#print axioms LogRank.PPT.Packing.rank_protocol
#print axioms LogRank.PPT.Packing.Represents.protocol
#print axioms LogRank.PPT.Packing.xor_bound
