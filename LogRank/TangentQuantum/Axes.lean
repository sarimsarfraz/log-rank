module
public import LogRank.TangentQuantum.Rms
public import LogRank.CubePower.Blocks

/-! Normalized coordinate functions in a signal eigenbasis. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable [DecidableEq S] (s : Signal μ S)

def axes : Frame S :=
  ⟨s.ensemble.state.U,s.ensemble.state.U_left,s.ensemble.state.U_right⟩

def mass (i : S) := s.ensemble.state.eigen i

def axis (i : S) := (axes s).U.col i

def coord (i : S) (x : X) := s.v x ⬝ᵥ axis s i

def wave (i : S) (x : X) := (√(mass s i))⁻¹ * coord s i x

def coef (g : X → ℝ) (i : S) := μ.E fun x => wave s i x * g x

lemma mass_sum : ∑ i, mass s i = 1 := s.ensemble.state.eigen_sum

lemma mass_nn (i : S) : 0 ≤ mass s i := s.ensemble.state.eigen_nonneg i

lemma axes_second : (axes s).op (mass s) = second μ s.v := s.ensemble.state.spectral

lemma axis_orth (i j : S) : axis s i ⬝ᵥ axis s j = if i = j then 1 else 0 := by
  rw [axis,axis,← gram_dot,(axes s).left,Matrix.one_apply]

lemma axis_unit (i : S) : axis s i ⬝ᵥ axis s i = 1 := (axes s).col_unit i

lemma axis_norm (i : S) : vnorm (axis s i) = 1 := by
  rw [vnorm,axis_unit,Real.sqrt_one]

lemma axis_frame (u v : S → ℝ) :
    ∑ i, (u ⬝ᵥ axis s i) * (v ⬝ᵥ axis s i) = u ⬝ᵥ v := by
  simp only [dotProduct_comm u (axis s _),dotProduct_comm v (axis s _)]
  change ((axes s).Uᵀ *ᵥ u) ⬝ᵥ ((axes s).Uᵀ *ᵥ v) = _
  rw [mv_dot,transpose_transpose,mulVec_mulVec,(axes s).right,one_mulVec]

lemma axis_parseval (u : S → ℝ) :
    ∑ i, (u ⬝ᵥ axis s i)^2 = u ⬝ᵥ u := by simp only [sq,axis_frame]

lemma axis_image (i : S) :
    second μ s.v *ᵥ axis s i = mass s i • axis s i := by
  ext k
  rw [← axes_second, axis]
  change ((axes s).op (mass s) * (axes s).U) k i = _
  rw [Frame.op_act,Matrix.mul_diagonal,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

lemma coord_inner (i : S) (v : S → ℝ) :
    μ.E (fun x => coord s i x * (s.v x ⬝ᵥ v)) = mass s i * (axis s i ⬝ᵥ v) := by
  rw [← smul_eq_mul, ← smul_dotProduct, ← axis_image]
  have h (x : X) : projector (s.v x) *ᵥ axis s i = coord s i x • s.v x := by
    ext j
    simp [projector, vecMulVec_mulVec, coord, mul_comm]
  simp only [second,Matrix.sum_mulVec,smul_mulVec,h,sum_dotProduct,smul_dotProduct,smul_eq_mul,
    Law.E]

lemma coord_sq (i : S) :
    μ.E (fun x => coord s i x ^ 2) = mass s i := by
  simpa only [coord,sq,axis_unit,mul_one] using coord_inner s i (axis s i)

lemma coef_dot (v : S → ℝ) (i : S) :
    coef s (fun x => s.v x ⬝ᵥ v) i = √(mass s i) * (axis s i ⬝ᵥ v) := by
  rw [coef]
  simp only [wave,mul_assoc,Law.E_mul_left,coord_inner]
  rw [← mul_assoc]
  rcases (mass_nn s i).eq_or_lt with hz|hp
  · simp [← hz]
  · have he : (√(mass s i))⁻¹ * mass s i = √(mass s i) := by
      apply (mul_right_injective₀ (by positivity : √(mass s i) ≠ 0))
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul,Real.mul_self_sqrt hp.le]
    rw [he]

lemma wave_zero (i : S) (hi : mass s i = 0) (x : X) : wave s i x = 0 := by simp [wave,hi]

lemma wave_orth (i j : S) :
    μ.E (fun x => wave s i x * wave s j x) =
      if i = j ∧ 0 < mass s i then 1 else 0 := by
  have hh := coef_dot s (axis s j) i
  change μ.E (fun x => wave s i x * (s.v x ⬝ᵥ axis s j)) = _ at hh
  rw [axis_orth] at hh
  conv_lhs =>
    arg 2
    ext x
    rhs
    unfold wave coord
  conv_lhs =>
    arg 2
    ext x
    rw [mul_left_comm]
  rw [Law.E_mul_left,hh]
  by_cases h : i = j
  · subst j
    rcases (mass_nn s i).eq_or_lt with hz|hp
    · simp [← hz]
    · simp [hp, inv_mul_cancel₀ (by positivity : √(mass s i) ≠ 0)]
  · simp [h]

lemma wave_energy (i : S) : μ.E (fun x => wave s i x ^ 2) ≤ 1 := by
  simp only [sq,wave_orth]
  split <;> norm_num

end LogRank.TangentQuantum
