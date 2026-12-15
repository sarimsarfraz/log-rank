module
public import LogRank.PPTMessage.Tensor

/-! Contractions under permutation, sign change and tensor product. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


lemma trace_reorder (e : J ≃ I) (T : Mat I) :
    (T.submatrix e e).trace = T.trace :=
  e.sum_comp (fun i => T i i)

lemma Contraction.submatrix {T : Mat I} (h : Contraction T) (e : J ≃ I) :
    Contraction (T.submatrix e e) := by
  intro v
  let w : I → ℂ := v ∘ e.symm
  have he (i : J) : (T.submatrix e e *ᵥ v) i = (T *ᵥ w) (e i) := by
    rw [mulVec_apply,mulVec_apply,dotProduct,dotProduct,← e.sum_comp (fun j => Matrix.row T (e i) j * w j)]
    simp [w,Matrix.row]
  simp only [he]
  rw [e.sum_comp (fun i => ‖(T *ᵥ w) i‖^2)]
  exact (h w).trans_eq (e.symm.sum_comp (fun j => ‖v j‖^2))

lemma Contraction.neg {T : Mat I} (h : Contraction T) : Contraction (-T) := by
  intro v
  simpa only [neg_mulVec,Pi.neg_apply,norm_neg] using h v

lemma Test.neg {T : Mat (I × J)} (h : Test T) : Test (-T) :=
  ⟨h.1.neg,h.2.1.neg,h.2.2.neg⟩

lemma Contraction.kron {T : Mat I} {R : Mat J} (ht : Contraction T) (hr : Contraction R) :
    Contraction (T ⊗ₖ R) := by
  intro v
  let w (i : I) := R *ᵥ fun j => v (i,j)
  have he (i : I) (j : J) :
      ((T ⊗ₖ R) *ᵥ v) (i,j) = (T *ᵥ fun k => w k j) i := by
    simp only [mulVec,dotProduct,w,Fintype.sum_prod_type,kroneckerMap_apply,
      Finset.mul_sum,mul_assoc]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [he]
  rw [sum_comm]
  refine (sum_le_sum fun j _ => ht (fun i => w i j)).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun i _ => hr (fun j => v (i,j))

omit [Fintype I] [Fintype J] in
lemma herm_kron {T : Mat I} {R : Mat J} (ht : T.IsHermitian) (hr : R.IsHermitian) :
    (T ⊗ₖ R).IsHermitian := by
  rw [IsHermitian,conjTranspose_kronecker,ht.eq,hr.eq]

lemma Test.trace_real {T : Mat (I × J)} (h : Test T) (ρ : State I) (σ : State J) :
    (score T ρ σ : ℂ) = (T * (ρ.A ⊗ₖ σ.A)).trace := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,
    h.1.eq,(herm_kron ρ.psd.isHermitian σ.psd.isHermitian).eq,trace_mul_comm]

end LogRank.PPT
