module
public import LogRank.TangentSeed.Certificate

/-! Allowing an error in the coefficient before changing physical coordinates. -/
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

lemma root_bound (ht : Θ.PosSemidef) (htr : Θ.trace ≤ 4) :
    fnorm (root ht) ≤ 2 := by
  rw [fnorm,hs2_tr,root_gram,sqrt_le_iff]
  exact ⟨by norm_num,htr.trans (by norm_num)⟩

lemma perturb (ht : Θ.PosSemidef) (htr : Θ.trace ≤ 4) (Y B : Matrix W V ℝ) :
    nuclear (Y * root ht) ≤ nuclear (B * root ht) + 2 * fnorm (B-Y) := by
  have h := variation (B * root ht) (Y * root ht)
  rw [← Matrix.sub_mul] at h
  have hh := h.trans ((schatten' _ _).trans
    (mul_le_mul_of_nonneg_left (root_bound ht htr) (fnorm_nn _)))
  linarith only [(abs_le.mp hh).1]

variable {R ε w G : ℝ} {Z : Matrix W V ℝ}

theorem Metric.robust (h : Metric X ht p A Ω) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (X * root ht)) (hz : Controlled Z Ω R ε)
    (hr : 0 < R) (he : 0 ≤ ε) (hw : 0 ≤ w) (he' : ε*G ≤ w/2)
    {Y B : Matrix W V ℝ} (hg : fnorm (Y*A) ≤ G) (htest : w ≤ ip Z (Y*A))
    (hb : 16 * R * fnorm (B-Y) ≤ w) :
    nuclear (X * root ht) * (w/(4*R)) ≤ nuclear (B * root ht) := by
  have hh := h.gain hz hr he hw he' hg htest
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hh,hb,mul_le_mul_of_nonneg_right hl hw,
    mul_le_mul_of_nonneg_left (perturb ht htr Y B) hr.le]

end LogRank.TangentSeed
