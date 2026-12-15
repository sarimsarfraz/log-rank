module
public import LogRank.PowersEntropy.Spec

/-! Quadratic tests and the spectral resolution of a state. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ X : Type} [Fintype ι] [Fintype κ] [Fintype X]

lemma quad_trace (F : Mat ι) (v : ι → ℝ) : quad F v = (F * projector v).trace := by
  rw [projector,mul_vecMulVec,trace_vecMulVec,quad,dotProduct_comm]

lemma quad_nonneg {F : Mat ι} (hF : F.PosSemidef) (v : ι → ℝ) : 0 ≤ quad F v := by
  simpa only [quad,star_trivial] using hF.dotProduct_mulVec_nonneg v

lemma quad_sum {J : Type} (s : Finset J) (F : J → Mat ι) (v : ι → ℝ) :
    quad (∑ i ∈ s, F i) v = ∑ i ∈ s, quad (F i) v := by
  simp only [quad_trace,Finset.sum_mul,trace_sum]

lemma quad_smul (r : ℝ) (F : Mat ι) (v : ι → ℝ) :
    quad (r • F) v = r * quad F v := by
  simp only [quad_trace,Matrix.smul_mul,trace_smul,smul_eq_mul]

lemma quad_sub (F G : Mat ι) (v : ι → ℝ) :
    quad (F-G) v = quad F v - quad G v := by
  simp only [quad_trace,sub_mul,trace_sub]

lemma quad_one [DecidableEq ι] (v : ι → ℝ) : quad (1 : Mat ι) v = v ⬝ᵥ v := by
  rw [quad,one_mulVec]

lemma quad_projector (v w : ι → ℝ) : quad (projector v) w = (v ⬝ᵥ w)^2 := by
  rw [quad_trace,projector,projector,mul_vecMulVec,trace_vecMulVec,vecMulVec_mulVec]
  have he : MulOpposite.op (v ⬝ᵥ w) • v = (v ⬝ᵥ w) • v := by
    ext i
    simp [mul_comm]
  rw [he,smul_dotProduct,smul_eq_mul,sq]

lemma quad_compress (T : Matrix ι κ ℝ) (F : Mat ι) (v : κ → ℝ) :
    quad (Tᵀ * F * T) v = quad F (T *ᵥ v) := by
  rw [quad,quad,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    vecMul_transpose]

omit [Fintype ι] in
lemma posSemidef_projector (v : ι → ℝ) : (projector v).PosSemidef := by
  simpa only [projector,star_trivial] using posSemidef_vecMulVec_self_star v

lemma quad_state (e : Ensemble X ι) (v : ι → ℝ) :
    quad e.state.A v = e.μ.E (fun x => (e.s x ⬝ᵥ v)^2) := by
  simp only [Ensemble.state,quad_sum,quad_smul,quad_projector,Law.E]

lemma Ensemble.mean_test (e : Ensemble X ι) (F : Mat ι) :
    e.μ.E (e.test F) = (F * e.state.A).trace := by
  simp only [Law.E,test,quad_trace,state,Finset.mul_sum,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul]

lemma Ensemble.iso_quad (e : Ensemble X ι) {C : ℝ} (h : e.Isotropic C) (v : ι → ℝ) :
    quad e.state.A v ≤ C * (v ⬝ᵥ v) / Fintype.card ι := by
  rw [quad_trace,trace_mul_comm,← e.mean_test]
  simpa only [projector,trace_vecMulVec] using h (projector v) (posSemidef_projector v)

namespace State

variable (ρ : State ι) [DecidableEq ι]

lemma U_left : ρ.Uᵀ * ρ.U = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact Unitary.coe_star_mul_self ρ.psd.isHermitian.eigenvectorUnitary

lemma U_right : ρ.U * ρ.Uᵀ = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact Unitary.coe_mul_star_self ρ.psd.isHermitian.eigenvectorUnitary

lemma spectral : ρ.U * diagonal ρ.eigen * ρ.Uᵀ = ρ.A := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (ρ.psd.isHermitian.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)).symm

lemma eigen_nonneg (i : ι) : 0 ≤ ρ.eigen i := by
  rw [eigen,Matrix.IsHermitian.eigenvalues_eq]
  exact ρ.psd.dotProduct_mulVec_nonneg _

lemma eigen_sum : ∑ i, ρ.eigen i = 1 := by
  rw [← ρ.tr,← ρ.spectral,trace_mul_cycle,ρ.U_left,one_mul,trace_diagonal]

def spectrum : Law ι := ⟨ρ.eigen,ρ.eigen_nonneg,ρ.eigen_sum⟩

lemma H_spectrum : ρ.H = ρ.spectrum.H := rfl

lemma H_nonneg : 0 ≤ ρ.H := ρ.spectrum.H_nonneg

lemma trace_log_self : (ρ.A * ρ.logM).trace = -ρ.H := by
  rw [← ρ.spectral,logM,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (ρ.U * diagonal ρ.eigen),ρ.U_left,Matrix.mul_one,
    Matrix.mul_assoc ρ.U,diagonal_mul_diagonal,trace_mul_cycle,
    ρ.U_left,one_mul,trace_diagonal,H,neg_neg]

lemma rel_eq (σ : State ι) : ρ.rel σ = -ρ.H - (ρ.A * σ.logM).trace := by
  rw [rel,mul_sub,trace_sub,trace_log_self]

end State
end LogRank.PowersEntropy
