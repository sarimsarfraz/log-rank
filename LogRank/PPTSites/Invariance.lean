module
public import LogRank.PPTSites.Base
public import LogRank.PPTEntropy.Factor

/-! Entropy and positivity under a change of index, and strict positivity of marginals. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace State

lemma pull_posDef {G : State A} (hg : G.A.PosDef) (e : B ≃ A) : (G.pull e).A.PosDef :=
  hg.submatrix e.injective

lemma leftMarg_posDef {G : State (A × B)} (hg : G.A.PosDef) : G.leftMarg.A.PosDef := by
  have : Nonempty B := G.nonempty.map Prod.snd
  rw [leftMarg]
  exact posDef_sum univ_nonempty fun _ _ => hg.submatrix fun _ _ h => congrArg Prod.fst h

lemma rightMarg_posDef {G : State (A × B)} (hg : G.A.PosDef) : G.rightMarg.A.PosDef :=
  leftMarg_posDef (pull_posDef hg _)

lemma pull_entropy [DecidableEq A] [DecidableEq B] (G : State A) (e : B ≃ A) :
    (G.pull e).H = G.H := by
  let M := G.factor.submatrix e id
  have h₁ : M * Mᴴ = (G.pull e).A := by
    ext i j
    rw [pull_apply,← G.factor_right]
    rfl
  have h₂ : Mᴴ * M = G.factorᴴ * G.factor := by
    ext i j
    exact Equiv.sum_comp e (fun k => star (G.factor k i) * G.factor k j)
  let W : State A := ⟨G.factorᴴ * G.factor,posSemidef_conjTranspose_mul_self _,
    by rw [trace_mul_comm,G.factor_right,G.tr]⟩
  exact (gram_entropy (W := W) h₁ h₂).trans (gram_entropy (W := W) G.factor_right rfl).symm

end State

end LogRank.PPT
