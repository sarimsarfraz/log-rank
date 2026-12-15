module
public import LogRank.TangentSeed.Metric

/-! Exact transport for any new stack, regardless of how its law was selected. -/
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

lemma state_root_norm (Ω : State V) : fnorm (root Ω.psd) = 1 := by
  rw [fnorm,hs2_tr,root_gram,Ω.tr,sqrt_one]

lemma Metric.pos (h : Metric X ht p A Ω) : 0 < p := by linarith [h.lower]

theorem Metric.transport (h : Metric X ht p A Ω) (Y : Matrix W V ℝ) :
    nuclear (Y * root ht) = p * nuclear ((Y*A) * root Ω.psd) := by
  let E := p • (A * root Ω.psd)
  have he : root ht * (root ht)ᵀ = E * Eᵀ := by
    unfold E
    rw [root_symm,root_mul,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      transpose_mul,root_symm,← Matrix.mul_assoc,Matrix.mul_assoc A,root_mul,← sq,h.exactness]
  rw [cogram_eq he]
  unfold E
  rw [Matrix.mul_smul,← Matrix.mul_assoc,ScaleNuclear.scale,abs_of_pos h.pos]

lemma Metric.estimate (h : Metric X ht p A Ω) (Y : Matrix W V ℝ) :
    nuclear (Y * root ht) ≤ p * fnorm (Y*A) := by
  rw [h.transport]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  exact (schatten' _ _).trans_eq (by rw [state_root_norm,mul_one])

lemma Metric.energy (h : Metric X ht p A Ω) : fnorm (X*A)^2 ≤ 1 := by
  rw [fnorm_sq,hs2_tr]
  exact h.dom.trace_le.trans_eq Ω.tr

lemma Metric.variation (h : Metric X ht p A Ω) {Y : Matrix W V ℝ} {δ : ℝ}
    (hd : 0 ≤ δ) (he : δ * nuclear (X * root ht) < nuclear (Y * root ht)) :
    δ^2/4 < fnorm (Y*A)^2 := by
  have hv : δ/2 < fnorm (Y*A) := by
    apply lt_of_mul_lt_mul_left _ h.pos.le
    exact lt_of_le_of_lt (by linarith only [mul_le_mul_of_nonneg_left h.second hd] :
      p * (δ/2) ≤ δ * nuclear (X * root ht)) (he.trans_le (h.estimate Y))
  rw [show δ^2/4 = (δ/2)^2 by ring]
  exact pow_lt_pow_left₀ hv (by positivity) (by decide)

end LogRank.TangentSeed
