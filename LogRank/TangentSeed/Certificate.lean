module
public import LogRank.TangentSeed.Transport

/-! Reading a weighted pairing against a certificate with an approximate covariance bound. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V]
  {Θ D Q C A : Mat V} {X : Matrix U V ℝ}

variable {p : ℝ} {ht : Θ.PosSemidef} {Ω : State V}

/-- R bounds the norm of the leading factor. The covariance scale is R squared. -/
def Controlled (Z : Matrix W V ℝ) (Ω : State V) (R ε : ℝ) : Prop :=
  ∃ Δ : Mat V, Δ.PosSemidef ∧ Δ.trace ≤ ε^2 ∧ Dom (Zᵀ * Z) (R^2 • Ω.A + Δ)

variable {R ε w G : ℝ} {Z : Matrix W V ℝ}

lemma Controlled.factor (h : Controlled Z Ω R ε) (hr : 0 ≤ R) (he : 0 ≤ ε) :
    ∃ T : Matrix W V ℝ, Op T R ∧ fnorm (Z - T * root Ω.psd) ≤ ε := by
  obtain ⟨Δ,hp,ht',hd⟩ := h
  have hu : Dom (Zᵀ * Z)
      ((R • root Ω.psd)ᵀ * (R • root Ω.psd) + (root hp)ᵀ * root hp) := by
    rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_gram,root_gram,← sq]
    exact hd
  obtain ⟨T,hT,hf⟩ := approximate_factor hr hu
  refine ⟨T,hT,hf.trans ?_⟩
  rwa [fnorm_iff he,hs2_tr,root_gram]

lemma Controlled.test (h : Controlled Z Ω R ε) (hr : 0 < R) (he : 0 ≤ ε)
    (D : Matrix W V ℝ) :
    ip Z D ≤ R * nuclear (D * root Ω.psd) + ε * fnorm D := by
  obtain ⟨T,hT,hf⟩ := h.factor hr.le he
  have hs := op_dual hT hr (D * root Ω.psd)
  rw [← root_symm Ω.psd,← right_adjoint,root_symm] at hs
  have hu := (le_abs_self _).trans ((ip_bound (Z - T * root Ω.psd) D).trans
    (mul_le_mul_of_nonneg_right hf (fnorm_nn _)))
  rw [ip_sub] at hu
  linarith only [hu,hs]

theorem Metric.gain (h : Metric X ht p A Ω) (hz : Controlled Z Ω R ε)
    (hr : 0 < R) (he : 0 ≤ ε) (hw : 0 ≤ w) (he' : ε*G ≤ w/2)
    {Y : Matrix W V ℝ} (hg : fnorm (Y*A) ≤ G) (htest : w ≤ ip Z (Y*A)) :
    nuclear (X * root ht) * w / 2 ≤ R * nuclear (Y * root ht) := by
  have hh := htest.trans (hz.test hr he _)
  have h₁ : w/2 ≤ R * nuclear (Y*A * root Ω.psd) := by
    linarith only [hh,he',mul_le_mul_of_nonneg_left hg he]
  rw [h.transport Y]
  linarith only [mul_le_mul_of_nonneg_left h₁ h.pos.le,mul_le_mul_of_nonneg_right h.first hw]

end LogRank.TangentSeed
