module

public import LogRank.TangentResidual.Upper
public import LogRank.TangentAlgebra.Cost

/-!
# The centered residual criterion from the one-sided square inequality
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentResidual
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function TangentAlgebra

variable {X Y W V : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W] [DecidableEq V]
  {ν : Law X} {μ : Law Y} {s : Y → V → ℝ} {n : ℕ}
  {f : X → Matrix (Graded W n) V ℝ} {M η H l : ℝ}

lemma centered_triangle (μ : Law Y) (s : Y → V → ℝ) (ν : Law X)
    (f : X → Matrix (Graded W n) V ℝ) :
    pairing μ s ν f ≤ pairing μ s ν (center ν f) + nuclear (matMean ν f * thetaRoot μ s) := by
  have h := weightedStack_lower ν (fun x => f x * thetaRoot μ s)
  rw [center_mul,matMean_mul,weightedStack_mul,weightedStack_mul] at h
  exact h

private lemma bounds (n : ℕ) (hM : 1 ≤ M) :
    16 * residualGain n M ≤ polynomialGain n M ∧
    16 * productBound n * residualGain n M ≤ polynomialGain n M ∧
    16 * productBound n * √M * residualGain n M ^ 2 ≤ polynomialGain n M := by
  have hs : 1 ≤ √M := (one_le_sqrt.mpr hM)
  have hp := productBound_one n
  have he := residualGain_budget n hM
  have hg := residualGain_pos n M
  have hu := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (show (0:ℝ) ≤ 16 * productBound n by positivity) hs) hg.le).trans he
  refine ⟨(mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hp)
    hg.le).trans hu,hu,?_⟩
  exact (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hg.le (residualGain_le_one _ _) (by decide : 2 ≠ 0))
    (by positivity : 0 ≤ 16 * productBound n * √M)).trans he

private lemma scalar_contradiction {a e L : ℝ} (hM : 1 ≤ M)
    (hl : 0 < l) (hl' : l ≤ L) (he : e ≤ residualGain n M * L)
    (ht : L ≤ e + a) :
    residualGain n M * l^2 ≤ polynomialGain n M * a^2 ∧
    ∀ (_ : 0 ≤ e), residualGain n M * l^2 +
        (productBound n * √M * e^2 + productBound n * (residualGain n M * l^2)) <
      polynomialGain n M * a^2 := by
  obtain ⟨hu,hv,hw⟩ := bounds n hM
  have hL := hl.trans_le hl'
  have h₀ := (polynomialGain_pos n M)
  have h₁ := residualGain_pos n M
  have h₂ := productBound_one n
  have hx : L ≤ 2*a := by
    linarith only [he,ht,mul_le_mul_of_nonneg_right (residualGain_half n M) hL.le]
  have hy : L^2 ≤ 4*a^2 := by nlinarith only [pow_le_pow_left₀ hL.le hx 2]
  have hz : 0 < polynomialGain n M * L^2 := by positivity
  have hA := mul_le_mul_of_nonneg_right hu (sq_nonneg L)
  have hB := mul_le_mul_of_nonneg_right hv (sq_nonneg L)
  have hC := mul_le_mul_of_nonneg_right hw (sq_nonneg L)
  have hD := mul_le_mul_of_nonneg_left hy h₀.le
  have hE := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hl' 2) h₁.le
  refine ⟨by linarith only [hz,hA,hD,hE],fun h₃ => ?_⟩
  have hF := mul_le_mul_of_nonneg_left hE (zero_le_one.trans h₂)
  have hG := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₃ he 2)
    (by positivity : 0 ≤ productBound n * √M)
  linarith only [hz,hA,hB,hC,hD,hE,hF,hG]

theorem criterion_of_one_sided (h : OneSided) : Criterion := by
  intro X Y V W _ _ _ _ _ n M η H l μ s ν f hn hr hs _ hf hl hl' hη ht
  by_contra! he
  obtain ⟨hsmall,hlo⟩ := scalar_contradiction hr.hM hl hl' he (centered_triangle μ s ν f)
  have hb := h hn hr (matMean_symm hs)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (fnorm_nn _)
      ((matMean_fnorm _ _).trans hf) 2) hr.hη).trans (hη.trans hsmall))
  let B := matMean ν (fun x => square (f x))
  let A := square (matMean ν f)
  let T := (doubleSample μ s)ᵀ
  have hc := centered_upper hr hf
  have hu : nuclear (A*T) ≤ nuclear (B*T) + nuclear ((B-A)*T) := by
    rw [Matrix.sub_mul]
    apply le_trans _ (ScaleNuclear.sub_le _ _)
    rw [sub_sub_cancel]
  have hv := hb.trans (hu.trans (add_le_add ht hc))
  apply (hlo (ScaleNuclear.nonneg _)).not_ge
  exact hv.trans (add_le_add le_rfl (add_le_add le_rfl (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hη (productBound_pos _).le)))

theorem projected_of_criterion (h : Criterion) : Projected := by
  intro X Y V W _ _ _ _ _ n M η H l κ ζ μ s ν f P hn hr hs hH hf hl hl' hη hp ht hk hz he
  exact h hn hr hs hH hf hl hl' hη ((projected_upper hf hp ht hk hz).trans he)

end LogRank.TangentResidual

