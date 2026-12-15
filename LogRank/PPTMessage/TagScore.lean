module
public import LogRank.PPTMessage.Tagged

/-! A classical tag averages the corresponding acceptance scores. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


lemma blocks_trace (T : K → Mat I) (B : Mat I) (P : Mat K) :
    (blocks T * (P ⊗ₖ B)).trace = ∑ k, P k k * (T k * B).trace := by
  have he (k : K) (i : I) :
      (blocks T * (P ⊗ₖ B)) (k,i) (k,i) = P k k * (T k * B) i i := by
    simp only [blocks,Matrix.mul_apply,Fintype.sum_prod_type,of_apply,ite_mul,
      zero_mul,← Finset.ite_sum_zero,Finset.sum_ite_eq,mem_univ,ite_true,kroneckerMap_apply,
      Finset.mul_sum,mul_left_comm (T k _ _) (P k k)]
  simp only [trace,diag_apply,Fintype.sum_prod_type,he,Finset.mul_sum]

lemma tag_state (ρ : State I) (σ : State J) (τ : State K) :
    ρ.A ⊗ₖ (σ.tensor τ).A =
      (τ.A ⊗ₖ (ρ.A ⊗ₖ σ.A)).submatrix (pullTag I J K) (pullTag I J K) := by
  ext ⟨i,j,k⟩ ⟨i',j',k'⟩
  simp only [State.tensor,kroneckerMap_apply,submatrix_apply,pullTag,Equiv.coe_fn_mk]
  ring

lemma tag_score {T : K → Mat (I × J)} (h : ∀ k, Test (T k))
    (ρ : State I) (σ : State J) (τ : State K) :
    score (tagged T) ρ (σ.tensor τ) = ∑ k, (τ.A k k).re * score (T k) ρ σ := by
  rw [score,tag_state,tagged,submatrix_mul_equiv,trace_reorder,blocks_trace,Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← (h k).trace_real,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re]

end LogRank.PPT
