module
public import LogRank.TangentSeed.Fidelity
public import LogRank.TangentAlgebra.Tensor

/-! A bounded change of physical coordinates without an inverse. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V]
  {Θ D Q C A : Mat V} {X : Matrix U V ℝ}

variable {p : ℝ}

/-- A bounded matrix together with a state that pushes forward to the
original covariance after renormalization. -/
structure Metric (X : Matrix U V ℝ) (ht : Θ.PosSemidef)
    (p : ℝ) (A : Mat V) (Ω : State V) : Prop where
  lower : 1/2 ≤ p
  first : nuclear (X * root ht) ≤ p
  second : p ≤ 2 * nuclear (X * root ht)
  bounded : Op A 8
  dom : Dom ((X*A)ᵀ * (X*A)) Ω.A
  exactness : p^2 • (A * Ω.A * Aᵀ) = Θ

lemma rescale_op (hc : C.PosSemidef) (hs : Contractive ((1/16:ℝ) • C))
    (hp : 1/2 ≤ p) : Op ((√p)⁻¹ • root hc) 8 := by
  have hh : Op (root hc) 4 := by
    refine ⟨by norm_num,fun v => ?_⟩
    have hv := hs.le v
    rw [PowersEntropy.quad_smul] at hv
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (vnorm_nn _))
    rw [vnorm_sq,← quad_gram,root_gram,mul_pow,vnorm_sq]
    linarith
  have he : 1/2 ≤ √p := Real.le_sqrt_of_sq_le (by linarith)
  refine (hh.scale (inv_nonneg.mpr (sqrt_nonneg _))).mono ?_
  rw [inv_mul_le_iff₀ (by linarith : 0 < √p)]
  linarith

lemma rescale_gram (hc : C.PosSemidef) (hp : 0 < p)
    (ha : A = (√p)⁻¹ • root hc) : A * Aᵀ = p⁻¹ • C := by
  rw [ha,transpose_smul,root_symm,Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_mul,
    ← mul_inv, mul_self_sqrt hp.le]

omit [DecidableEq V] in
lemma rescale_trace (he : A * Aᵀ = p⁻¹ • C) (hp : 0 < p)
    (hh : (C * D).trace = p) : (Aᵀ * D * A).trace = 1 := by
  rw [trace_mul_cycle,he,Matrix.smul_mul,trace_smul,hh,smul_eq_mul,
    inv_mul_cancel₀ hp.ne']

omit [DecidableEq V] in
lemma rescale_exact (he : A * Aᵀ = p⁻¹ • C) (hp : 0 < p)
    (h : C * D * C = Θ) : p^2 • (A * (Aᵀ * D * A) * Aᵀ) = Θ := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ A Aᵀ,he,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,h,
    show p^2*p⁻¹*p⁻¹=1 by field_simp,one_smul]

theorem metric (ht : Θ.PosSemidef) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (X * root ht)) :
    ∃ p A Ω, Metric X ht p A Ω := by
  obtain ⟨D,hd⟩ := ridge (gram_psd X) ht htr
  obtain ⟨C,hc,he,hs⟩ := hd.metric ht
  obtain ⟨hu,hv⟩ := hd.fidelity ht htr
  rw [fidelity_trace hd.pd.posSemidef ht hc he] at hu hv
  let p := (C * D).trace
  have hp : 1/2 ≤ p := hl.trans hu
  have hp' : 0 < p := by linarith
  let A := (√p)⁻¹ • root hc
  have ha : A * Aᵀ = p⁻¹ • C := rescale_gram hc hp' rfl
  let Ω : State V := ⟨Aᵀ * D * A,psd_compress hd.pd.posSemidef A,rescale_trace ha hp' rfl⟩
  refine ⟨p,A,Ω,hp,hu,?_,rescale_op hc hs hp,?_,rescale_exact ha hp' he⟩
  · unfold p
    linarith
  · rw [transpose_mul]
    simpa only [Ω,Matrix.mul_assoc] using hd.gram.compress A

end LogRank.TangentSeed
