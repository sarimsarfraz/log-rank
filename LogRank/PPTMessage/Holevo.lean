module
public import LogRank.PPTMessage.Product

/-! Subadditivity for the Holevo information of a conditional product. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


variable [DecidableEq I] [DecidableEq J]

lemma mean_tensor_subadditive (μ : Law X) (ρ : X → State I) (σ : X → State J) :
    (mean μ (fun x => (ρ x).tensor (σ x))).H ≤ (mean μ ρ).H + (mean μ σ).H := by
  let A := mean μ ρ
  let B := mean μ σ
  let w (i : I) (j : J) :=
    μ.E (fun x => readout A.basisM (ρ x) i * readout B.basisM (σ x) j)
  have hw (i : I) (j : J) : 0 ≤ w i j :=
    μ.E_nonneg fun x => mul_nonneg (readout_nn _ _ _) (readout_nn _ _ _)
  have ha (i : I) : ∑ j, w i j = A.eig i := by
    unfold w
    simp only [Law.E]
    rw [sum_comm]
    simp only [← Finset.mul_sum,readout_sum B.right,mul_one]
    exact readout_eig μ ρ i
  have hb (j : J) : ∑ i, w i j = B.eig j := by
    unfold w
    simp only [Law.E]
    rw [sum_comm]
    simp only [← Finset.mul_sum,← Finset.sum_mul,readout_sum A.right,one_mul]
    exact readout_eig μ σ j
  let C := mean μ (fun x => (ρ x).tensor (σ x))
  refine (C.diag_in (A.basisM ⊗ₖ B.basisM) (basis_unitary A.right B.right)).trans ?_
  rw [Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) (subadditive A.spectrum B.spectrum w hw ha hb)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg Real.negMulLog ?_
  change readout _ (mean μ _) (i,j) = _
  rw [readout_mean]
  simp only [readout_tensor,w]

theorem holevo_tensor (μ : Law X) (ρ : X → State I) (σ : X → State J) :
    holevo μ (fun x => (ρ x).tensor (σ x)) ≤ holevo μ ρ + holevo μ σ := by
  simp only [holevo,State.entropy_tensor,Law.E_add]
  linarith only [mean_tensor_subadditive μ ρ σ]

end LogRank.PPT
