module
public import LogRank.TangentArity.Mark

/-! A common mark correction for an arbitrary list of positive energies. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {T X I V : Type} [Fintype T] [Fintype X] [Fintype I] [Fintype V]
  [DecidableEq I] [DecidableEq V] {μ : Law X} {u : Signal μ I}
  {H : T → Mat I} {L : T → ℝ} {c : ℝ}

theorem simultaneous (hu : u.ensemble.Isotropic 2) (a : Signal μ V)
    (hc : 0 ≤ c) (hh : ∀ t, (H t).PosSemidef) (hl : ∀ t, 0 < L t)
    (hs : 2*c*(∑ t, (L t)⁻¹ * (H t).trace) ≤ (Fintype.card I:ℝ)) :
    ∃ G : Measurement Bool I, (∀ i, Op (G.F i) 1) ∧
      -1 ≤ ((extend V G).law (u.prod a).ensemble.state).E (penalty c) ∧
      ∀ t, Dom ((G.F false)ᵀ * H t * G.F false) (L t • (1:Mat I)) := by
  let F := ∑ t, (L t)⁻¹ • H t
  have hp : F.PosSemidef := posSemidef_sum _ fun t _ =>
    (hh t).smul (inv_nonneg.mpr (hl t).le)
  let J := High.make hp zero_le_one
  refine ⟨gate J,gate_op J,mark_cost hu a J hc ?_,fun t => ?_⟩
  · simpa only [F,trace_sum,trace_smul,smul_eq_mul] using hs
  · have hd : Dom ((L t)⁻¹ • H t) F := by
      intro v
      dsimp only [F]
      rw [quad_sum]
      exact single_le_sum (f:=fun t => quad ((L t)⁻¹ • H t) v)
        (fun t _ => quad_nonneg ((hh t).smul (inv_nonneg.mpr (hl t).le)) v) (mem_univ t)
    have he := ((hd.compress ((gate J).F false)).trans (gate_dom J)).scale (hl t).le
    rwa [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ (hl t).ne',one_smul] at he

end LogRank.TangentArity.Cut
