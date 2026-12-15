module
public import LogRank.PowersEntropy.Tensor.Outcomes

/-!
# Comparing a common input to independent inputs

Each factor has a pure-state preparation with the same input law.
Registers may have different dimensions and different preparations.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {I X : Type} [Fintype X] {μ : Law X}
  {β : I → Type} [∀ i, Fintype (β i)]

structure Bundle (μ : Law X) (β : I → Type) [∀ i, Fintype (β i)] where
  v : ∀ i, X → β i → ℝ
  unit : ∀ i x, 0 < μ x → v i x ⬝ᵥ v i x = 1

namespace Bundle
variable (B : Bundle μ β)

def factor (i : I) : Ensemble X (β i) := ⟨μ,B.v i,B.unit i⟩

variable [Fintype I] [DecidableEq I]

def common : Ensemble X (∀ i, β i) where
  μ := μ
  s x := productVec fun i => B.v i x
  unit x hx := by rw [productVec_dot]; simp only [B.unit _ x hx,prod_const_one]

def independent : Ensemble (I → X) (∀ i, β i) where
  μ := μ.samples I
  s x := productVec fun i => B.v i (x i)
  unit x hx := by
    rw [productVec_dot]
    exact prod_eq_one fun i _ => B.unit i _ (Law.tensor_pos (fun _ => μ) hx i)

lemma product_state : B.independent.state.A = productMat (fun i => (B.factor i).state.A) := by
  ext a b
  rw [Ensemble.state_apply,productMat,Matrix.of_apply]
  simp only [Ensemble.state_apply,independent,factor,productVec,← prod_mul_distrib]
  exact samples_E_prod μ (fun i x => B.v i x (a i) * B.v i x (b i))

lemma ac : B.common.state.AC B.independent.state := by
  intro v hv
  rw [quad_state,Law.E] at hv ⊢
  have he := (sum_eq_zero_iff_of_nonneg (fun y _ =>
    mul_nonneg (B.independent.μ.nn y) (sq_nonneg (B.independent.s y ⬝ᵥ v)))).mp hv
  refine sum_eq_zero fun x _ => ?_
  change μ x * _ = 0
  rcases (μ.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul]
  have hy : 0 < B.independent.μ (fun _ => x) :=
    prod_pos (fun _ _ => hx)
  exact mul_eq_zero_of_right _ ((mul_eq_zero.mp
    (he (fun _ => x) (mem_univ _))).resolve_left hy.ne')

variable [∀ i, DecidableEq (β i)]

lemma independent_H : B.independent.state.H = ∑ i, (B.factor i).state.H :=
  State.product_H _ _ B.product_state

lemma rel : B.common.state.rel B.independent.state =
    ∑ i, (B.factor i).state.H - B.common.state.H := by
  have he : B.common.μ.E (B.common.test B.independent.state.logM) =
      μ.E (fun x => ∑ i, (B.factor i).test (B.factor i).state.logM x) := by
    apply μ.E_congr
    intro x hx
    exact quad_log_product _ _ B.product_state (fun i => B.v i x) (fun i => B.unit i x hx)
      (fun i => (B.factor i).outcome_ac hx)
  have hf : μ.E (fun x => ∑ i, (B.factor i).test (B.factor i).state.logM x) =
      -∑ i, (B.factor i).state.H := by
    rw [Law.E_sum,← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => (B.factor i).mean_log
  rw [State.rel_eq,trace_mul_comm,← Ensemble.mean_test,he,hf]
  ring

lemma rel_eq : B.common.state.rel B.independent.state =
    B.independent.state.H - B.common.state.H := by
  rw [B.rel,B.independent_H]

end Bundle
end LogRank.PowersEntropy
