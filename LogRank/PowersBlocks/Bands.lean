module
public import LogRank.PowersBlocks.Spectral

/-! Spectral projections of an unnormalized positive matrix. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

namespace Spectrum
variable (s : Spectrum ι) [DecidableEq α] (f : ι → α)

def band (a : α) := s.rot (fun i => if f i = a then 1 else 0)

def measure : Measurement α ι where
  F := s.band f
  symm _ := s.transpose _
  idem a := by
    rw [band,s.rot_mul]
    exact congrArg s.rot (funext fun i => by by_cases h : f i = a <;> simp [h])
  orth a b h := by
    rw [band,band,s.rot_mul,← s.rot_zero]
    exact congrArg s.rot (funext fun i => by
      by_cases he : f i = a
      · simp [he,h]
      simp [he])
  total := by
    simp only [band]
    rw [s.rot_sum,← s.rot_one]
    exact congrArg s.rot (funext fun i => by simp)

omit [Fintype α]

lemma band_mat (a : α) : s.band f a * s.mat =
    s.rot (fun i => if f i = a then s.v i else 0) := by
  rw [band,mat,s.rot_mul]
  exact congrArg s.rot (funext fun i => by simp [ite_mul])

lemma trace_band (a : α) : (s.band f a * s.mat).trace =
    ∑ i, if f i = a then s.v i else 0 := by rw [s.band_mat,s.rot_trace]

lemma quad_band (a : α) (x : ι → ℝ) : quad (s.band f a) x =
    ∑ i, if f i = a then ((s.Uᵀ *ᵥ x) i)^2 else 0 := by
  rw [band,s.qrot]
  exact sum_congr rfl fun i _ => by simp [ite_mul]

lemma le_band (a : α) (x : ι → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, f i = a → 1 ≤ u * s.v i) :
    quad (s.band f a) x ≤ u * quad s.mat x := by
  rw [s.quad_band,mat,s.qrot,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  by_cases he : f i = a
  · rw [ite_eq_left he]
    exact le_mul_of_one_le_left (sq_nonneg _) (h i he)
  rw [ite_eq_right he]
  exact mul_nonneg (mul_nonneg hu (s.nn i)) (sq_nonneg _)

lemma band_sandwich (a : α) (x : ι → ℝ) {u : ℝ}
    (h : ∀ i, f i = a → s.v i ≤ u) :
    quad s.mat (s.band f a *ᵥ x) ≤ u * quad (s.band f a) x := by
  rw [← quad_compress,show (s.band f a)ᵀ = s.band f a from s.transpose _,s.band_mat,band,s.rot_mul,s.qrot,s.qrot,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases he : f i = a
  · simp only [he,ite_true,mul_one,one_mul]
    exact mul_le_mul_of_nonneg_right (h i he) (sq_nonneg _)
  simp [he]

lemma commute {Q : Mat ι} (h : Q * s.mat = s.mat * Q) (g : ℝ → ℝ) :
    Q * s.rot (g ∘ s.v) = s.rot (g ∘ s.v) * Q := by
  let W := s.Uᵀ * Q * s.U
  have hm : W * diagonal s.v = diagonal s.v * W := by
    have he := congrArg (fun M => s.Uᵀ * M * s.U) h
    have hv : s.U * diagonal s.v = s.mat * s.U := by
      rw [mat,rot,Matrix.mul_assoc _ s.Uᵀ,s.left,Matrix.mul_one]
    have hu : diagonal s.v * s.Uᵀ = s.Uᵀ * s.mat := by
      rw [mat,rot,← Matrix.mul_assoc,← Matrix.mul_assoc,s.left,one_mul]
    unfold W
    rw [Matrix.mul_assoc,hv,← Matrix.mul_assoc,Matrix.mul_assoc s.Uᵀ Q s.mat]
    simpa only [Matrix.mul_assoc] using (show s.Uᵀ * (Q * s.mat) * s.U =
      diagonal s.v * (s.Uᵀ * Q * s.U) by
      rw [← Matrix.mul_assoc (diagonal s.v),← Matrix.mul_assoc (diagonal s.v),hu]
      simpa only [Matrix.mul_assoc] using he)
  have hm' : W * diagonal (g ∘ s.v) = diagonal (g ∘ s.v) * W := by
    ext i j
    have he := congrArg (fun M : Mat ι => M i j) hm
    simp only [mul_diagonal,diagonal_mul] at he ⊢
    rw [mul_comm (s.v i)] at he
    rw [mul_comm ((g ∘ s.v) i)]
    by_cases hz : W i j = 0
    · rw [hz,zero_mul,zero_mul]
    exact congrArg (fun z => W i j * g z) (mul_left_cancel₀ hz he)
  have hh := congrArg (fun M => s.U * M * s.Uᵀ) hm'
  dsimp only [W] at hh
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,s.right,one_mul] at hh
  simpa only [rot,Matrix.mul_assoc,s.right,Matrix.mul_one] using hh

end Spectrum
end LogRank.PowersBlocks
