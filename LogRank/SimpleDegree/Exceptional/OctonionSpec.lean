module
public import LogRank.SimpleDegree.Exceptional.Freudenthal
public import LogRank.SimpleDegree.Exceptional.TrialityModel
public import LogRank.StructuralSpec

/-! Exceptional matrix families built from split octonions. -/
@[expose] public section
noncomputable section
namespace LogRank

open Exceptional

/-- Every occurrence may choose its own field, group and central quotient. -/
def OctonionFactor (S : Type) [Group S] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F),
    CentralImage (splitG2 F) S ∨ CentralImage (splitF4 F) S ∨
    CentralImage (splitE6 F) S ∨ CentralImage (splitE7 F) S ∨
    (∃ σ : F →+* F, σ ≠ RingHom.id F ∧ Function.Involutive σ ∧
      CentralImage (twistedE6 σ) S) ∨
    (∃ σ : F →+* F, σ ≠ RingHom.id F ∧ (∀ x, σ (σ (σ x)) = x) ∧
      CentralImage (triality σ) S)

end LogRank
