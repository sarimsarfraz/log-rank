module
public import LogRank.TangentStates.Marginal

/-! Hilbert–Schmidt costs of the two inverse-weight factors. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra CubeJets
variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

def leftFactor (a : Signal μ ι) (κ : Type) [DecidableEq κ] :=
  recRoot a.ensemble.state.psd ⊗ₖ (1 : Mat κ)

def rightFactor (ι : Type) [DecidableEq ι] (b : Signal μ κ) :=
  (1 : Mat ι) ⊗ₖ recRoot b.ensemble.state.psd

theorem recRoot_prod (a : Signal μ ι) (b : Signal μ κ) :
    recRoot (a.independent b).ensemble.state.psd = rightFactor ι b * (leftFactor a κ)ᵀ := by
  unfold leftFactor rightFactor
  rw [kron_trans,transpose_one,symm_of_psd (recRoot_psd _),← mul_kronecker_mul,
    one_mul,mul_one,← recRoot_tensor]
  congr 1
  exact reference_eq a b

lemma first_cost (a : Signal μ ι) (b : Signal μ κ) :
    hs2 (root (a.prod b).ensemble.state.psd * leftFactor a κ) ≤ (Fintype.card ι : ℝ) := by
  rw [hs2_tr,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (root _)ᵀ,root_gram,
    trace_mul_cycle,leftFactor,kron_trans,transpose_one,symm_of_psd (recRoot_psd _),
    ← mul_kronecker_mul,one_mul,first_trace]
  have ht := (recRoot_low a.ensemble.state.psd).trace_le
  rwa [trace_mul_cycle,trace_one] at ht

lemma second_small (a : Signal μ ι) (b : Signal μ κ) :
    Small (root (a.prod b).ensemble.state.psd * rightFactor ι b) := by
  let C := recRoot b.ensemble.state.psd
  have hp := recRoot_psd b.ensemble.state.psd
  have hc : Cᵀ = C := symm_of_psd hp
  have ha := (marginal_dom a b).compress (rightFactor ι b)
  have hh : Dom ((rightFactor ι b)ᵀ * (a.prod b).ensemble.state.A * rightFactor ι b) 1 := by
    refine ha.trans ?_
    change Dom (((1:Mat ι) ⊗ₖ C)ᵀ * (1 ⊗ₖ b.ensemble.state.A) * (1 ⊗ₖ C)) 1
    rw [kron_trans,transpose_one,hc,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul]
    have hb := psd_compress b.ensemble.state.psd C
    rw [hc] at hb
    simpa only [one_kronecker_one] using kron_dom (PosSemidef.one (n := ι)) hb
      PosSemidef.one PosSemidef.one (Dom.refl _) (recRoot_low b.ensemble.state.psd)
  intro v
  rw [← quad_gram,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (root _)ᵀ,root_gram,
    ← quad_one v]
  exact hh _

lemma second_cost (a : Signal μ ι) (b : Signal μ κ) :
    hs2 ((a.prod b).ensemble.state.A * rightFactor ι b) ≤ 1 := by
  have ht := (second_small a b).hs_right (root (a.prod b).ensemble.state.psd)
  rwa [← Matrix.mul_assoc,root_mul,hs2_tr (root _),root_gram,State.tr] at ht

end LogRank.TangentStates
