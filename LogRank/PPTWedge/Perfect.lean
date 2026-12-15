module
public import LogRank.PPTWedge.Four
public import LogRank.PPTWedge.Unit

/-! The normalized product of exterior coordinates is symmetric and accepted perfectly. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


lemma symmetric_perfect (S : Type) [Fintype S] [DecidableEq S] :
    ∃ w : (S → Local S) → ℂ,
      (∀ (σ : Perm S) (s : S → Local S), w (s ∘ σ) = w s) ∧
      ∃ hw : ∑ s, ‖w s‖ ^ 2 = 1, Perfect (testFour (Letters S)) w hw := by
  obtain ⟨c, hc⟩ := scale_unit orientation (orientation_ne (S := S) (F := Fin 4))
  refine ⟨fun s => c * orientation s, ?_, hc, perfect_of_fixed hc ?_⟩
  · intro σ s
    exact congrArg (c * ·) (orientation_even (F := Fin 4) ⟨2, rfl⟩ σ s)
  · intro i j h r
    change testFour (Letters S) *ᵥ (c • slice h r) = c • slice h r
    rw [mulVec_smul, slice_fixed]

end LogRank.PPT.Wedge
