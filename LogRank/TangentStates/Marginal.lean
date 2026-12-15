module
public import LogRank.TangentStates.Reciprocal

/-! The two marginals of a preparation and the operator bound from separability. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra CubeJets
variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

omit [DecidableEq ι] in
lemma signal_entry (a : Signal μ ι) (i j : ι) :
    a.ensemble.state.A i j = μ.E (fun x => a.v x i * a.v x j) := by
  simp only [Signal.ensemble,Ensemble.state,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    projector,vecMulVec_apply,Law.E]

omit [DecidableEq ι] [DecidableEq κ] in
theorem reference_eq (a : Signal μ ι) (b : Signal μ κ) :
    (a.independent b).ensemble.state.A = a.ensemble.state.A ⊗ₖ b.ensemble.state.A := by
  ext i j
  rw [signal_entry,kron_entry,signal_entry,signal_entry]
  change (μ.samples Bool).E (fun ω =>
    a.v (ω true) i.1 * b.v (ω false) i.2 * (a.v (ω true) j.1 * b.v (ω false) j.2)) = _
  rw [samples_bool μ (fun x z => a.v x i.1*b.v z i.2 * (a.v x j.1*b.v z j.2)),
    ← μ.E_mul_left]
  refine μ.E_congr fun z _ => ?_
  rw [← μ.E_mul_right]
  exact μ.E_congr fun _ _ => by ring

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma pair_projector (v : ι → ℝ) (w : κ → ℝ) :
    projector (pairVec v w) = projector v ⊗ₖ projector w := by
  ext i j
  simp only [kron_entry,projector,vecMulVec_apply,pairVec]
  ring

omit [DecidableEq κ] in
theorem marginal_dom (a : Signal μ ι) (b : Signal μ κ) :
    Dom (a.prod b).ensemble.state.A ((1:Mat ι) ⊗ₖ b.ensemble.state.A) := by
  have he : (1:Mat ι) ⊗ₖ b.ensemble.state.A =
      average μ (fun x => (1:Mat ι) ⊗ₖ projector (b.v x)) := by
    ext i j
    rw [kron_entry,signal_entry]
    simp only [average,Law.E,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,kron_entry,
      projector,vecMulVec_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  intro v
  change quad (average μ (fun x => projector (pairVec (a.v x) (b.v x)))) v ≤ _
  rw [quad_average,quad_average]
  refine μ.E_mono fun x hx => ?_
  rw [pair_projector]
  have hv : Dom (projector (a.v x)) 1 := by
    intro w
    rw [quad_projector,quad_one]
    simpa only [a.unit x hx,one_mul] using dot_cs (a.v x) w
  exact kron_dom (posSemidef_projector _) (posSemidef_projector _) PosSemidef.one
    (posSemidef_projector _) hv (Dom.refl _) v

omit [DecidableEq ι] in
theorem first_trace (a : Signal μ ι) (b : Signal μ κ) (T : Mat ι) :
    ((T ⊗ₖ (1:Mat κ)) * (a.prod b).ensemble.state.A).trace =
      (T * a.ensemble.state.A).trace := by
  rw [← (a.prod b).ensemble.mean_test,← a.ensemble.mean_test]
  refine μ.E_congr fun x hx => ?_
  change quad (T ⊗ₖ (1:Mat κ)) (pairVec (a.v x) (b.v x)) = quad T (a.v x)
  rw [quad,kron_pair,one_mulVec,pair_dot_full,b.unit x hx,mul_one]
  rfl

end LogRank.TangentStates
