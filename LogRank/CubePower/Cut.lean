module
public import LogRank.CubePower.EffectNorm

/-! Two Loewner estimates from a spectral threshold. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {A W F : Mat ι} {θ : ℝ}

structure Cut (A : Mat ι) (θ : ℝ) (W : Mat ι) : Prop where
  symm : Wᵀ = W
  idem : W * W = W
  high : Dom (θ • W) A
  low : Dom ((1 - W)ᵀ * A * (1 - W)) (θ • (1 : Mat ι))

theorem cut_exists (h : A.PosSemidef) (ht : 0 ≤ θ) : ∃ W, Cut A θ W := by
  let e := frame h.isHermitian
  let f := h.isHermitian.eigenvalues
  let g := fun i => if θ ≤ f i then (1:ℝ) else 0
  have he : e.op f = A := spectral _
  refine ⟨e.op g,e.op_symm g,?_,?_,?_⟩
  · rw [e.op_mul]
    exact congrArg _ (funext fun i => by simp [g])
  · rw [e.op_scale,← he]
    exact e.op_dom fun i => by
      unfold g
      split
      next hi => simpa using hi
      next => rw [mul_zero]; exact spectral_nn h _
  rw [← e.op_one,e.op_sub,e.op_symm,← he,e.op_mul,e.op_mul,e.op_scale]
  refine e.op_dom fun i => ?_
  unfold g
  split
  next => simpa using ht
  next hi => simpa using (le_of_not_ge hi)

namespace Cut
variable (h : Cut A θ W)

include h
lemma effect : Contractive W := contractive_of_projection h.symm h.idem

lemma symm_low : (1 - W)ᵀ = 1 - W := by rw [transpose_sub,transpose_one,h.symm]

lemma idem_low : (1-W) * (1-W) = 1-W := by
  rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,Matrix.mul_one,h.idem,sub_self,sub_zero]

lemma effect_low : Contractive (1-W) := contractive_of_projection h.symm_low h.idem_low

lemma cost : θ * W.trace ≤ A.trace := by simpa only [trace_smul,smul_eq_mul] using h.high.trace_le

lemma pair_low (hf : F.PosSemidef) :
    ((1-W)ᵀ * F * (1-W) * A).trace ≤ θ * F.trace := by
  have ht := h.low.pair hf
  rw [h.symm_low,trace_mul_cycle,← Matrix.mul_assoc,trace_mul_cycle]
  rw [h.symm_low,Matrix.smul_mul,one_mul,trace_smul,smul_eq_mul] at ht
  simpa only [Matrix.mul_assoc] using ht

end Cut

omit [DecidableEq ι] in
lemma transpose_bound {T : Matrix ι κ ℝ} (ht : 0 ≤ θ)
    (h : ∀ v, (T *ᵥ v) ⬝ᵥ (T *ᵥ v) ≤ θ * (v ⬝ᵥ v)) (w : ι → ℝ) :
    (Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w) ≤ θ * (w ⬝ᵥ w) := by
  let v := Tᵀ *ᵥ w
  have hs := (dot_cs w (T *ᵥ v)).trans (mul_le_mul_of_nonneg_left (h v) (dot_nn _))
  rw [mv_dot] at hs
  change (v ⬝ᵥ v)^2 ≤ _ at hs
  by_contra! hh
  change θ * (w ⬝ᵥ w) < v ⬝ᵥ v at hh
  have hv := mul_lt_mul_of_pos_right hh ((mul_nonneg ht (dot_nn w)).trans_lt hh)
  linarith

end LogRank.CubePower
