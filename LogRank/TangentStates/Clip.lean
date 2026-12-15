module
public import LogRank.TangentStates.Geometric

/-! A reference-preserving contraction for singular, noncommuting covariances. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B D C : Mat ι} {L : ℝ}

omit [Fintype ι] in
lemma complement (h : Contractive C) : Contractive (1-C) := ⟨h.2, by simpa using h.1⟩

lemma change_loss (hd : D.PosSemidef) (hc : Contractive C)
    (hdc : C * D * C = A) (h : Dom A D) :
    ((1-C)*A).trace ≤ D.trace - A.trace := by
  have hh := h.pair hc.2
  rw [trace_mul_comm,trace_mul_comm D,Matrix.sub_mul,one_mul,trace_sub] at hh
  have hp := (effect_sq hc).pair hd
  rw [symm_of_psd hc.1,← trace_mul_cycle,hdc] at hp
  rw [Matrix.sub_mul,one_mul,trace_sub] at hh ⊢
  linarith

structure Clip (A B : Mat ι) (L : ℝ) (C : Mat ι) : Prop where
  effect : Contractive C
  same : Dom (C * A * C) A
  other : Dom (C * B * C) (L • A)
  loss : ((1-C)*A).trace ≤ 2/L

/-- Adding a scalar matrix of trace at most 1/L avoids support inverses. -/
theorem clip (ha : A.PosSemidef) (hb : B.PosSemidef) (ht : B.trace ≤ 1)
    (hl : 0 < L) : ∃ C, Clip A B L C := by
  let δ := L⁻¹ / ((Fintype.card ι : ℝ) + 1)
  let D := A + L⁻¹ • B + δ • (1 : Mat ι)
  have hp : 0 < δ := by unfold δ; positivity
  have hf : (L⁻¹ • B).PosSemidef := hb.smul (inv_nonneg.mpr hl.le)
  have hi : (δ • (1 : Mat ι)).PosDef := PosDef.one.smul hp
  have hd : D.PosDef := PosDef.posSemidef_add (ha.add hf) hi
  have h₁ : Dom A D := by
    apply Dom.of_psd
    rw [show D-A = L⁻¹ • B + δ • (1 : Mat ι) by unfold D; abel]
    exact hf.add hi.posSemidef
  have h₂ : Dom (L⁻¹ • B) D := by
    apply Dom.of_psd
    rw [show D-L⁻¹ • B = A + δ • (1 : Mat ι) by unfold D; abel]
    exact ha.add hi.posSemidef
  obtain ⟨C,hc,he⟩ := solve hd ha
  have hw := solve_small hd hc (show Dom (C*D*C) D by rwa [he])
  have h₃ := h₁.compress C
  have h₄ := (h₂.compress C).scale hl.le
  rw [symm_of_psd hc,he] at h₃
  rw [symm_of_psd hc,he,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    mul_inv_cancel₀ hl.ne',one_smul] at h₄
  refine ⟨C,hw,h₃,h₄,(change_loss hd.posSemidef hw he h₁).trans ?_⟩
  unfold D
  rw [trace_add,trace_add,trace_smul,trace_smul,trace_one,
    smul_eq_mul,smul_eq_mul]
  have hδ : δ * (Fintype.card ι:ℝ) ≤ L⁻¹ := by
    have h := div_mul_cancel₀ L⁻¹ (by positivity : (Fintype.card ι:ℝ)+1 ≠ 0)
    unfold δ at *
    nlinarith
  rw [div_eq_mul_inv]
  linarith [mul_le_of_le_one_right (inv_nonneg.mpr hl.le) ht]

end LogRank.TangentStates
