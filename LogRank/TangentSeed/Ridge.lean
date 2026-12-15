module
public import LogRank.TangentStates.Clip
public import LogRank.TangentAlgebra.Stack
public import LogRank.ScaleNuclear.Root

/-! A ridge in the first Gram alone. The physical covariance can stay singular. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V]
  {Θ D Q C : Mat V} {X : Matrix U V ℝ}

structure Ridge (Q Θ D : Mat V) : Prop where
  pd : D.PosDef
  gram : Dom Q D
  physical : Dom ((1/256:ℝ) • Θ) D
  price : (D-Q).trace ≤ 1/16

theorem ridge (hq : Q.PosSemidef) (ht : Θ.PosSemidef) (htr : Θ.trace ≤ 4) :
    ∃ D, Ridge Q Θ D := by
  let δ := (1/256:ℝ) / ((Fintype.card V:ℝ) + 1)
  let D := Q + (1/256:ℝ) • Θ + δ • (1 : Mat V)
  have hp : 0 < δ := by unfold δ; positivity
  have hi : (δ • (1 : Mat V)).PosDef := PosDef.one.smul hp
  have ha := ht.smul (by norm_num : (0:ℝ) ≤ 1/256)
  have he : D-Q = (1/256:ℝ) • Θ + δ • (1 : Mat V) := by unfold D; abel
  refine ⟨D,PosDef.posSemidef_add (hq.add ha) hi,Dom.of_psd ?_,Dom.of_psd ?_,?_⟩
  · rw [he]
    exact ha.add hi.posSemidef
  · rw [show D-(1/256:ℝ) • Θ = Q + δ • (1 : Mat V) by unfold D; abel]
    exact hq.add hi.posSemidef
  · rw [he,trace_add,trace_smul,trace_smul,trace_one,smul_eq_mul,smul_eq_mul]
    have h : δ * ((Fintype.card V:ℝ)+1) = 1/256 := div_mul_cancel₀ _ (by positivity)
    linarith

lemma Ridge.metric (h : Ridge Q Θ D) (ht : Θ.PosSemidef) :
    ∃ C : Mat V, C.PosSemidef ∧ C * D * C = Θ ∧ Contractive ((1/16:ℝ) • C) := by
  obtain ⟨C,hc,he⟩ := TangentStates.solve h.pd ht
  refine ⟨C,hc,he,TangentStates.solve_small h.pd (hc.smul (by norm_num : (0:ℝ) ≤ 1/16)) ?_⟩
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,he,show (1/16:ℝ)*(1/16)=1/256 by norm_num]
  exact h.physical

end LogRank.TangentSeed
