module

public import LogRank.Interaction.Clifford.Orthogonal
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Compression to the image of a Hermitian projection

Using the eigenvector matrix, select the columns for eigenvalue one.
A restriction to an invariant image inherits unitarity and every
eigenvalue bound. The compressed character is a partial trace.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An orthonormal coordinate frame for the range of a projection. -/
structure Frame (E : Matrix ι ι ℂ) where
  dim : ℕ
  J : Matrix ι (Fin dim) ℂ
  orth : Jᴴ * J = 1
  range : J * Jᴴ = E

private lemma diagonal_frame (d : ι → ℂ) (hd : ∀ i, d i * d i = d i) :
    Nonempty (Frame (Matrix.diagonal d)) := by
  let T := { i // d i ≠ 0 }
  let m := Fintype.card T
  let e : Fin m ≃ T := (Fintype.equivFin T).symm
  let f : Fin m → ι := fun j => (e j).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let J := (1 : Matrix ι ι ℂ).submatrix id f
  refine ⟨m,J,?_,?_⟩
  · rw [show J = (1 : Matrix ι ι ℂ).submatrix id f from rfl,
      Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.one_mul]
    exact Matrix.submatrix_one f hf
  ext i j
  rw [Matrix.mul_apply]
  simp only [J,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,
    Matrix.one_apply,ite_mul,one_mul,zero_mul]
  by_cases hi : d i = 0
  · have hn (k : Fin m) : i ≠ f k := by
      intro he
      exact (e k).property ((congrArg d he).symm.trans hi)
    simp [hn, Matrix.diagonal_apply,hi]
  let k := e.symm ⟨i,hi⟩
  have hk : f k = i := congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
  rw [sum_eq_single_of_mem k (mem_univ _)]
  · simp [hk, Matrix.diagonal_apply,(mul_eq_left₀ hi).mp (hd i),eq_comm]
  intro l _ hl
  rw [ite_eq_right (fun h => hl (hf (h.symm.trans hk.symm)))]

theorem frame_exists {E : Matrix ι ι ℂ} (ha : Eᴴ = E) (hi : E * E = E) : Nonempty (Frame E) := by
  have h : E.IsHermitian := ha
  let V : Matrix ι ι ℂ := h.eigenvectorUnitary
  let d : ι → ℂ := RCLike.ofReal ∘ h.eigenvalues
  have hv : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hd : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    unfold d
    rw [← h.conjStarAlgAut_star_eigenvectorUnitary, ← map_mul,hi]
  have hd' (i : ι) : d i * d i = d i := by
    rw [Matrix.diagonal_mul_diagonal] at hd
    simpa only [Matrix.diagonal_apply_eq] using congrArg (fun M => M i i) hd
  obtain ⟨F⟩ := diagonal_frame d hd'
  refine ⟨F.dim,V * F.J,?_,?_⟩
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,
      hv,Matrix.one_mul,F.orth]
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc V F.J,F.range]
  exact (h.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)).symm

def frame {E : Matrix ι ι ℂ} (ha : Eᴴ = E) (hi : E * E = E) : Frame E :=
  Classical.choice (frame_exists ha hi)

namespace Frame
section
omit [DecidableEq ι]
variable {E : Matrix ι ι ℂ} (F : Frame E)

theorem trace : E.trace = (F.dim:ℂ) := by
  conv_lhs => rw [← F.range, Matrix.trace_mul_comm,F.orth]
  rw [Matrix.trace_one,Fintype.card_fin]

@[simp] theorem mul_embedding : E * F.J = F.J := by
  have he := congrArg (· * F.J) F.range.symm
  rw [Matrix.mul_assoc,F.orth,Matrix.mul_one] at he
  exact he

@[simp] theorem adjoint_mul : F.Jᴴ * E = F.Jᴴ := by
  have he := congrArg (F.Jᴴ * ·) F.range.symm
  rw [← Matrix.mul_assoc,F.orth,Matrix.one_mul] at he
  exact he

theorem dim_pos (h : E ≠ 0) : 0 < F.dim := by
  by_contra! hz
  have hj : F.J = 0 := by
    ext i j
    exact False.elim (by have := j.isLt; omega)
  exact h (F.range.symm.trans (by rw [hj,Matrix.zero_mul]))

end
variable {E : Matrix ι ι ℂ} (F : Frame E)
variable {G : Type} [Group G] (U : URep G ι) (L : Subgroup G)
  (h : ∀ g ∈ L, U.mat g * E = E * U.mat g)

def compressed : URep L (Fin F.dim) where
  mat := {
    toFun g := F.Jᴴ * U.mat g * F.J
    map_one' := by rw [L.coe_one,map_one,Matrix.mul_one,F.orth]
    map_mul' g k := by
      rw [L.coe_mul,map_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.J,F.range,← Matrix.mul_assoc E,
          ← h _ k.property,Matrix.mul_assoc _ E,F.mul_embedding] }
  inv g := by
    change F.Jᴴ * U.mat ((g⁻¹:L):G) * F.J = (F.Jᴴ * U.mat (g:G) * F.J)ᴴ
    rw [L.coe_inv,U.inv,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem compressed_mat (g : L) :
    (F.compressed U L h).mat g = F.Jᴴ * U.mat (g:G) * F.J := rfl

theorem compressed_char (g : L) :
    (F.compressed U L h).chi g = (U.mat (g:G) * E).trace := by
  rw [URep.chi,compressed_mat,Matrix.mul_assoc,Matrix.trace_mul_comm,
    Matrix.mul_assoc,F.range]

theorem embedding_inter (g : L) :
    U.mat (g:G) * F.J = F.J * (F.compressed U L h).mat g := by
  rw [compressed_mat,← Matrix.mul_assoc,← Matrix.mul_assoc,F.range,← h _ g.property,
    Matrix.mul_assoc,F.mul_embedding]

theorem adjoint_inter (g : L) :
    F.Jᴴ * U.mat (g:G) = (F.compressed U L h).mat g * F.Jᴴ := by
  rw [compressed_mat,Matrix.mul_assoc,F.range,Matrix.mul_assoc,h _ g.property,
    ← Matrix.mul_assoc,F.adjoint_mul]

theorem eigen {g : L} {v : Fin F.dim → ℂ} {z : ℂ} (hv : v ≠ 0)
    (he : (F.compressed U L h).mat g *ᵥ v = z • v) :
    ∃ w : ι → ℂ, w ≠ 0 ∧ U.mat (g:G) *ᵥ w = z • w := by
  refine ⟨F.J *ᵥ v,?_,?_⟩
  · intro hw
    apply hv
    have hh := congrArg (F.Jᴴ *ᵥ ·) hw
    rw [Matrix.mulVec_mulVec,F.orth,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact hh
  rw [Matrix.mulVec_mulVec,F.embedding_inter U L h,← Matrix.mulVec_mulVec,he,
    Matrix.mulVec_smul]

theorem preserves_scalar {g : L} {z : ℂ} (he : U.mat (g:G) = z • (1 : Matrix ι ι ℂ)) :
    (F.compressed U L h).mat g = z • (1 : Matrix _ _ ℂ) := by
  rw [compressed_mat,he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,F.orth]

end Frame
end LogRank.Interaction.Clifford
