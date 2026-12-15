module

public import LogRank.ScaleAlgebra.Single

/-!
# Compressed tests on a symmetric matrix
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V I J : Type}

lemma energy_congr [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    (P : Matrix A I ℝ) (Q : Matrix B J ℝ) (G : Matrix I J ℝ) (X : Mat A) (Y : Mat B) :
    energy (act P Q G) X Y = energy G (act Pᵀ Pᵀ X) (act Qᵀ Qᵀ Y) := by
  rw [energy,act_comp,act_pair,energy]
  simp only [act,transpose_transpose,Matrix.mul_assoc]

lemma energy_project [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype W] [Fintype V] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {G : Matrix ((A → W) × I) ((B → V) × J) ℝ}
    (hg : act (symm W A ⊗ₖ (1 : Mat I)) (symm V B ⊗ₖ (1 : Mat J)) G = G)
    (X : Mat (A → W)) (Y : Mat (B → V)) (R : Mat I) (T : Mat J) :
    energy G (projectTest X ⊗ₖ R) (projectTest Y ⊗ₖ T) =
      energy G (X ⊗ₖ R) (Y ⊗ₖ T) := by
  have h := energy_congr (symm W A ⊗ₖ (1 : Mat I))
    (symm V B ⊗ₖ (1 : Mat J)) G (X ⊗ₖ R) (Y ⊗ₖ T)
  simp only [hg,kron_trans,symm_tr,transpose_one,act_kron,act_one] at h
  exact h.symm

variable [Fintype A] [DecidableEq A]

lemma cut_permute (S : Finset A) (x : Words W S) (y : Words W Sᶜ) (σ : Equiv.Perm (↥S)) :
    (cutWords W S).symm (x ∘ σ,y) = (cutWords W S).symm (x,y) ∘ within S (σ,1) := by
  apply (cutWords W S).injective
  rw [Equiv.apply_symm_apply]
  have hh := Equiv.congr_fun (within_cut W S (σ,1)) ((cutWords W S).symm (x,y))
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply] at hh
  exact hh.symm

variable [Fintype W]

lemma project_left [Fintype I] [DecidableEq I] (F : Matrix ((A → W) × I) J ℝ)
    (h : ∀ x i j (σ : Equiv.Perm A), F (x ∘ σ,i) j = F (x,i) j) :
    (symm W A ⊗ₖ (1 : Mat I)) * F = F := by
  ext ⟨x,i⟩ j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kron_entry,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  exact congrFun (symm_fixed (v := fun y => F (y,i) j) (fun y σ => h y i j σ)) x

variable [Fintype B] [DecidableEq B] [Fintype V] {G : Matrix (A → W) (B → V) ℝ}

lemma BiSymmetric.cut_fixed (hg : BiSymmetric G) (S : Finset A) (T : Finset B)
    [DecidableEq (Words W Sᶜ)] [DecidableEq (Words V Tᶜ)] :
    act (symm W S ⊗ₖ (1 : Mat (Words W Sᶜ))) (symm V T ⊗ₖ (1 : Mat (Words V Tᶜ)))
      (cutAt S T G) = cutAt S T G := by
  have hl : (symm W S ⊗ₖ (1 : Mat (Words W Sᶜ))) * cutAt S T G = cutAt S T G := by
    apply project_left
    intro x i j σ
    rw [cutAt,Matrix.submatrix_apply,Matrix.submatrix_apply,cut_permute]
    exact hg _ _ _ 1
  have hr : (symm V T ⊗ₖ (1 : Mat (Words V Tᶜ))) * (cutAt S T G)ᵀ = (cutAt S T G)ᵀ := by
    apply project_left
    intro x i j σ
    rw [transpose_apply,transpose_apply,cutAt,Matrix.submatrix_apply,Matrix.submatrix_apply,
      cut_permute]
    exact hg _ _ 1 _
  rw [act,hl]
  exact Matrix.transpose_injective (by rw [transpose_mul,transpose_transpose,hr])

lemma BiSymmetric.cut_energy (hg : BiSymmetric G) (S : Finset A) (T : Finset B)
    (X : Mat (Words W S)) (Y : Mat (Words V T)) (R : Mat (Words W Sᶜ)) (U : Mat (Words V Tᶜ)) :
    energy (cutAt S T G) (projectTest X ⊗ₖ R) (projectTest Y ⊗ₖ U) =
      energy (cutAt S T G) (X ⊗ₖ R) (Y ⊗ₖ U) :=
  energy_project (hg.cut_fixed S T) X Y R U

end LogRank.ScaleAlgebra
