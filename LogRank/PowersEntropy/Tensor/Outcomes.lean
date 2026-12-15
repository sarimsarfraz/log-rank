module
public import LogRank.PowersEntropy.Tensor.Products
public import LogRank.PowersEntropy.DPI.Overlap

/-! Measuring a pure state in a chosen eigenbasis. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]

lemma quad_diagonal (d v : ι → ℝ) : quad (diagonal d) v = ∑ i, d i * (v i)^2 := by
  rw [quad_trace]
  simp only [Matrix.trace,diag_apply,diagonal_mul,projector,vecMulVec_apply,sq]

namespace Resolution

variable {ρ : State ι} (D : Resolution ρ) (v : ι → ℝ) (hv : v ⬝ᵥ v = 1)

def outcomes (hv : v ⬝ᵥ v = 1) : Law ι where
  mass j := ((D.Wᵀ *ᵥ v) j)^2
  nn _ := sq_nonneg _
  total := by
    simp only [sq]
    change (D.Wᵀ *ᵥ v) ⬝ᵥ (D.Wᵀ *ᵥ v) = _
    rw [← quad_one,← quad_compress,transpose_transpose,Matrix.mul_one,D.right,quad_one,hv]

include hv in
lemma quad_logM : quad ρ.logM v = (D.outcomes v hv).E (fun j => log (D.w j)) := by
  rw [D.logM,show D.W * diagonal (log ∘ D.w) * D.Wᵀ =
    (D.Wᵀ)ᵀ * diagonal (log ∘ D.w) * D.Wᵀ by rw [transpose_transpose],
    quad_compress,quad_diagonal]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end Resolution

namespace Ensemble

variable (e : Ensemble X ι) {x : X}

lemma outcome_ac (hx : 0 < e.μ x) :
    (e.state.resolution.outcomes (e.s x) (e.unit x hx)).AC e.state.spectrum := by
  intro j hj
  let v := e.state.U.col j
  have hg : 0 < (e.s x ⬝ᵥ v)^2 := by
    rw [dotProduct_comm]
    exact hj
  change 0 < e.state.eigen j
  rw [← e.state.quad_eigen,quad_state,Law.E]
  exact (mul_pos hx hg).trans_le (single_le_sum
    (f := fun y => e.μ y * (e.s y ⬝ᵥ v)^2)
    (fun y _ => mul_nonneg (e.μ.nn y) (sq_nonneg _)) (mem_univ x))

lemma mean_log : e.μ.E (e.test e.state.logM) = -e.state.H := by
  rw [mean_test,trace_mul_comm,State.trace_log_self]

end Ensemble

variable {I : Type} [Fintype I] [DecidableEq I]
  {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

lemma quad_log_product (ρ : State (∀ i, β i)) (d : ∀ i, State (β i))
    (h : ρ.A = productMat fun i => (d i).A)
    (v : ∀ i, β i → ℝ) (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (ha : ∀ i, ((d i).resolution.outcomes (v i) (hv i)).AC (d i).spectrum) :
    quad ρ.logM (productVec v) = ∑ i, quad (d i).logM (v i) := by
  let D := State.productResolution d ρ h
  have hn : productVec v ⬝ᵥ productVec v = 1 := by
    rw [productVec_dot]
    simp only [hv,prod_const_one]
  let p := fun i => (d i).resolution.outcomes (v i) (hv i)
  let q := fun i => (d i).spectrum
  have hp : D.outcomes (productVec v) hn = Law.tensor p := by
    apply Law.ext
    intro x
    change (((productMat (fun i => (d i).U))ᵀ *ᵥ productVec v) x)^2 = _
    rw [productMat_transpose,productMat_mulVec,productVec,← Finset.prod_pow]
    rfl
  rw [D.quad_logM _ hn,hp]
  refine (tensor_E_log p q ha).trans ?_
  exact sum_congr rfl fun i _ =>
    ((d i).resolution.quad_logM (v i) (hv i)).symm

end LogRank.PowersEntropy
