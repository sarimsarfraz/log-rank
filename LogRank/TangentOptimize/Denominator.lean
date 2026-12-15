module
public import LogRank.TangentOptimize.FirstVariation

/-! A common scale for one bin of stationary points. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def scaledMap (P : Matrix Z V ℝ) (w : ℝ) := (2*w)⁻¹ • P

def offset (c : Z → ℝ) (w : ℝ) := (2*w)⁻¹ • c

def shift (P : Matrix Z V ℝ) (c : Z → ℝ) (w : ℝ) :=
  -((w^2)⁻¹ • (Pᵀ *ᵥ c))

def nextField (P : Matrix Z V ℝ) (c : Z → ℝ) (w : ℝ) (f : X → V → ℝ) (x : X) :=
  (2*w)⁻¹ • (P *ᵥ f x - c)

def bin (ρ β w : ℝ) (v : Z → ℝ) : Prop :=
  w^2 ≤ radial ρ v ∧ radial ρ v ≤ (1+β)*w^2

variable {P : Matrix Z V ℝ} {c : Z → ℝ} {v : Z → ℝ} {H R β ρ w : ℝ}

omit [Fintype X] [Fintype Z] in
lemma next_eq (P : Matrix Z V ℝ) (c : Z → ℝ) (w : ℝ) (f : X → V → ℝ) (x : X) :
    nextField P c w f x = scaledMap P w *ᵥ f x - offset c w := by
  rw [nextField,scaledMap,smul_mulVec,offset,smul_sub]

lemma bin.norm (hv : bin ρ β w v) (hw : 0 < w) (hb : β ≤ 1/100) :
    vnorm ((2*w)⁻¹ • v) ≤ 1 := by
  rw [vnorm_scale,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
  apply le_of_sq_le_sq _ (by positivity)
  rw [vnorm_sq]
  have h := hv.2
  unfold radial at h
  nlinarith only [h,sq_nonneg ρ,mul_le_mul_of_nonneg_right hb (sq_nonneg w),sq_nonneg w]

lemma bin.reciprocal (hv : bin ρ β w v) (hw : 0 < w) :
    |(radial ρ v)⁻¹ - (w^2)⁻¹| ≤ β*(w^2)⁻¹ := by
  have h₁ := hv.1
  have h₂ := hv.2
  have h₃ := lt_of_lt_of_le (by positivity) h₁
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (by positivity) h₁))]
  field_simp
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ β from nonneg_of_mul_nonneg_left
      (by linarith only [h₁,h₂] : 0 ≤ β*w^2) (by positivity))]

lemma penalty_eq (P : Matrix Z V ℝ) (c : Z → ℝ) (hw : 0 < w) (x : V → ℝ) :
    penaltyMap (scaledMap P w) *ᵥ x + shift P c w =
      x + (w^2)⁻¹ • (Pᵀ *ᵥ (P *ᵥ x - c)) := by
  rw [penaltyMap,add_mulVec,one_mulVec,smul_mulVec,← mulVec_mulVec,scaledMap,
    transpose_smul,smul_mulVec,smul_mulVec,Matrix.mulVec_smul,smul_smul,smul_smul,
    shift,mulVec_sub,smul_sub]
  rw [show (4:ℝ)*(2*w)⁻¹*(2*w)⁻¹ = (w^2)⁻¹ by field_simp; ring]
  abel

end LogRank.TangentOptimize
