module
public import LogRank.PowersEntropy.Support

/-!
# Orthogonal diagonalization without trace normalization

Each block cut out by a projective measurement may have arbitrary
trace, including zero. All operator functions here are finite sums.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

structure Spectrum (ι : Type) [Fintype ι] [DecidableEq ι] where
  U : Mat ι
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1
  v : ι → ℝ
  nn : ∀ i, 0 ≤ v i

namespace Spectrum

variable (s : Spectrum ι)

def rot (g : ι → ℝ) := s.U * diagonal g * s.Uᵀ

def mat := s.rot s.v

def ofState (ρ : State ι) : Spectrum ι :=
  ⟨ρ.U,ρ.U_left,ρ.U_right,ρ.eigen,ρ.eigen_nonneg⟩

lemma ofState_mat (ρ : State ι) : (ofState ρ).mat = ρ.A := ρ.spectral

lemma transpose (g : ι → ℝ) : (s.rot g)ᵀ = s.rot g := by
  simp only [rot,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

lemma rot_mul (f g : ι → ℝ) : s.rot f * s.rot g = s.rot (fun i => f i * g i) := by
  rw [rot,rot,rot,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ s.Uᵀ,
    s.left,Matrix.mul_one,Matrix.mul_assoc s.U,diagonal_mul_diagonal]

lemma rot_trace (f : ι → ℝ) : (s.rot f).trace = ∑ i, f i := by
  rw [rot,trace_mul_cycle,s.left,one_mul,trace_diagonal]

lemma rot_one : s.rot (fun _ => 1) = 1 := by rw [rot,diagonal_one,Matrix.mul_one,s.right]

lemma rot_zero : s.rot (fun _ => 0) = 0 := by simp [rot]

lemma rot_sum (g : α → ι → ℝ) : (∑ a, s.rot (g a)) = s.rot (fun i => ∑ a, g a i) := by
  simp only [rot,← Matrix.sum_mul,← Matrix.mul_sum]
  have he : (∑ a, diagonal (g a)) = diagonal (fun i => ∑ a, g a i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply]
    simp [Matrix.sum_apply,h]
  rw [he]

lemma change (f : ι → ℝ) : s.Uᵀ * s.rot f * s.U = diagonal f := by
  rw [rot,← Matrix.mul_assoc,← Matrix.mul_assoc,s.left,one_mul,
    Matrix.mul_assoc,s.left,Matrix.mul_one]

lemma trace : s.mat.trace = ∑ i, s.v i := s.rot_trace _

lemma unit (i : ι) : s.U.col i ⬝ᵥ s.U.col i = 1 := by
  rw [← quad_one,quad_col,Matrix.mul_one,s.left,one_apply_eq]

lemma value (i : ι) : quad s.mat (s.U.col i) = s.v i := by
  rw [quad_col,mat,s.change,diagonal_apply_eq]

lemma qrot (f : ι → ℝ) (x : ι → ℝ) :
    quad (s.rot f) x = ∑ i, f i * ((s.Uᵀ *ᵥ x) i)^2 := by
  have h := quad_compress s.Uᵀ (diagonal f) x
  rw [transpose_transpose] at h
  rw [rot,h,quad,dotProduct]
  exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

lemma squares (x : ι → ℝ) : (∑ i, ((s.Uᵀ *ᵥ x) i)^2) = x ⬝ᵥ x := by
  simpa only [s.rot_one,one_mul,quad_one] using (s.qrot (fun _ => 1) x).symm

def ofPSD (a : Mat ι) (h : a.PosSemidef) : Spectrum ι where
  U := h.isHermitian.eigenvectorUnitary
  left := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
  right := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary
  v := h.isHermitian.eigenvalues
  nn := by
    intro i
    rw [Matrix.IsHermitian.eigenvalues_eq]
    exact h.dotProduct_mulVec_nonneg _

lemma ofPSD_mat (a : Mat ι) (h : a.PosSemidef) : (ofPSD a h).mat = a := by
  rw [mat,rot,← conjTranspose_eq_transpose_of_trivial]
  exact (h.isHermitian.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)).symm

end Spectrum

end LogRank.PowersBlocks
