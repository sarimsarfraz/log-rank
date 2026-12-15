module
public import LogRank.TangentArity.High
public import LogRank.PowersBlocks.Bands

/-! An exact bounded multiplier for a nonzero spectral band. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks

variable {Z A : Type} [Fintype Z] [DecidableEq Z] [DecidableEq A]
  (s : PowersBlocks.Spectrum Z) (f : Z → A) (l : A) (c : ℝ)

def attenuate :=
  s.rot (fun i => if f i = l then c / s.v i else 0)

variable {s f l c}

theorem attenuation (hc : 0 < c) (h : ∀ i, f i = l → c ≤ s.v i) :
    Op (attenuate s f l c) 1 ∧
    attenuate s f l c * s.mat = c • s.band f l ∧
    Dom (attenuate s f l c * s.mat * (attenuate s f l c)ᵀ) s.mat := by
  let g := fun i => if f i = l then c / s.v i else 0
  have hg (i) : g i * g i ≤ 1 := by
    unfold g
    split
    · next hi =>
      have hp := hc.trans_le (h i hi)
      have hu := (div_le_one hp).mpr (h i hi)
      exact (mul_le_of_le_one_right (div_pos hc hp).le hu).trans hu
    norm_num
  change Op (s.rot g) 1 ∧ s.rot g * s.mat = c • s.band f l ∧
    Dom (s.rot g * s.mat * (s.rot g)ᵀ) s.mat
  refine ⟨Op.of_small ?_,?_,?_⟩
  · intro x
    rw [← quad_gram,s.transpose,s.rot_mul,s.qrot,← s.squares x]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hg i)
  · have hu (v : Z → ℝ) : c • s.rot v = s.rot (fun i => c*v i) := by
      change _ = s.U * diagonal (c • v) * s.Uᵀ
      rw [PowersBlocks.Spectrum.rot,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
    rw [PowersBlocks.Spectrum.mat,s.rot_mul,PowersBlocks.Spectrum.band,hu]
    congr 1
    ext i
    by_cases hi : f i = l
    · simp [g,hi,(hc.trans_le (h i hi)).ne']
    simp [g,hi]
  · intro x
    rw [s.transpose,PowersBlocks.Spectrum.mat,s.rot_mul,s.rot_mul,s.qrot,s.qrot]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (s.nn i) (hg i)

end LogRank.TangentArity.Cut
