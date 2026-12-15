module

public import LogRank.ScaleAdvance.Lower
public import LogRank.ScaleAdvance.Telescope

/-!
# The dimension step from the affine scenario comparison
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAdvance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open Finset Matrix ScaleAffine
open scoped Classical Matrix Kronecker

open Function

open ScaleCuts

lemma total_error {b : Step} {w : Work} (h : NumericStep replacementCheck b w) (δ : ℝ) :
    wordLoss b.m b.B₁ * (2*w.τ) +
      wordLoss b.m b.B₁ * ((wordLoss b.m b.B₁ * (2*w.τ) + δ) + b.η/3) ≤
    wordLoss b.m b.B₁ * (δ+b.η) := by
  have hv : 0 ≤ b.η/3 := div_nonneg b.heta.le (by norm_num)
  linarith only [h.loss,le_mul_of_one_le_left hv (loss_ge b),
    mul_le_mul_of_nonneg_left h.loss (zero_le_one.trans (loss_ge b))]

/-- Correct the coefficient, fit the normalized input, compare on one law and
then compress the base field. Both approximation errors persist on every
subsequent support, so the same covariance serves all the subsequent tests. -/
theorem advance (hc : ScenarioComparison) : Advance := by
  intro b w h X Z _ _ μ T f r hZ ht hT hr hu hf hb
  obtain ⟨μ₁,C,Y,v,h₁,s⟩ := first h hZ hf hb
  obtain ⟨μ₂,D,h₂,q⟩ := fit h s hZ ht (fun i => chart_shift (hT i) h₁)
    (hr.shift h₁) (hu.shift h₁)
  obtain ⟨μ₃,Γ,hp,h₃,ha⟩ :=
    hc h.comparison D q.valid q.orth q.cov
  obtain ⟨ν,g,h₄,hg,he,hg'⟩ := lower h q h₃
  have hn := h₃.trans h₄
  refine ⟨ν,g,C,Γ,hp,((h₁.trans h₂).trans h₃).step h₄ h.cost,
    hg,hg'.mono h.value,s.input.trans (input_dim h),chart_shift q.chart hn,?_⟩
  intro ρ W _ δ hρ hd guard P hP
  have hs := (q.near h hn he hg').shift hρ
  have ht : 0 ≤ 2*w.τ := by linarith only [h.hτ]
  have hd' := add_nonneg (mul_nonneg (zero_le_one.trans (loss_ge b)) ht) hd
  have hP' : comparison guard ρ D.fields P b.m .F (wordLoss b.m b.B₁ * (2*w.τ) + δ) :=
    hs.compare (m := b.m) (t := .F) (P := P) (g := guard) hP (output_one b) ht le_rfl
  have hq : comparison guard ρ D.fields (gaussian P hp b.B₀) b.m .G
      (wordLoss b.m b.B₁ * ((wordLoss b.m b.B₁ * (2*w.τ) + δ) + b.η/3)) :=
    ha (h₄.step hρ h.future) hd' guard P hP'
  intro I J _ _ _ _ hm
  exact hs.symm.compare (m := b.m) (t := .G) (P := gaussian P hp b.B₀) (g := guard)
    hq (output_one b) ht (total_error h δ) hm

#print axioms advance

end LogRank.ScaleAdvance
