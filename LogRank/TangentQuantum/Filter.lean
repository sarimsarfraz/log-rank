module
public import LogRank.TangentQuantum.Sylvester

/-! A diffuse part and an admissible complement without spectral bins. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


lemma marginal_filter [DecidableEq U] [DecidableEq Y] {R : Mat (U × Y)} (hr : R.PosSemidef) (ht : R.trace ≤ 1)
    (hu : 0 < Fintype.card U) {M : ℝ} (hm : 0 < M) :
    ∃ (C : Mat (U × Y)) (D : Mat Y), Contractive C ∧ D.PosSemidef ∧ D.trace ≤ 2 ∧
      Dom (C * R * Cᵀ) (((Fintype.card U : ℝ)/(2*M)) • ((1 : Mat U) ⊗ₖ D)) ∧
      Admissible (1-C) (√M) := by
  let t := 1 / ((Fintype.card Y : ℝ) + 1)
  let D := marg R + t • 1
  have ht' : 0 < t := by unfold t; positivity
  have hd : D.PosDef := PosDef.posSemidef_add (marg_psd hr) (PosDef.one.smul ht')
  let r := 2*M / Fintype.card U
  have hp : 0 < r := by unfold r; positivity
  obtain ⟨C,F,hc,hf,h₁,h₂,h₃⟩ := geometric_clip (kron_pd (PosDef.one : (1 : Mat U).PosDef) hd) hr hp
  refine ⟨C,D,hc,hd.posSemidef,?_,?_,op_effect (TangentStates.complement hc),?_⟩
  · have hh : t * (Fintype.card Y : ℝ) ≤ 1 := by
      unfold t
      rw [div_mul_eq_mul_div, one_mul,
        div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card Y + 1)]
      linarith
    unfold D
    rw [trace_add, trace_smul, smul_eq_mul, trace_one, marg_trace]
    linarith
  · have h := h₁.scale (inv_nonneg.mpr hp.le)
    rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul,
      show r⁻¹ = (Fintype.card U : ℝ) / (2*M) from inv_div _ _] at h
    exact h
  · have h := marg_dom h₃
    rw [marg_add, marg_right, marg_left, marg_smul] at h
    have h' : Dom (marg R) D := by
      apply Dom.of_psd
      unfold D
      rw [add_sub_cancel_left]
      exact PosSemidef.one.smul ht'.le
    have h'' := sylvester (marg_psd hf) hd (h.trans (h'.scale hp.le))
    refine tilt_of_marg (Real.sqrt_nonneg _) ?_
    have h4 := ((marg_dom h₂).trans h'').scale (Nat.cast_nonneg (α := ℝ) (Fintype.card U))
    rw [smul_smul, show (Fintype.card U : ℝ) * (r / 2) = M from by
      have hpos : 0 < (Fintype.card U : ℝ) := by exact_mod_cast hu
      unfold r
      field_simp] at h4
    rw [Real.sq_sqrt hm.le]
    exact h4

end LogRank.TangentQuantum
