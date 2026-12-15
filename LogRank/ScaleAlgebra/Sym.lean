module

public import LogRank.CubeJets.Norm
public import LogRank.CubeJets.Polar

/-!
# Finite tensor words and orthogonal symmetrization
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K A B W : Type}

/-- Matrix of the map sending basis vector `i` to basis vector `f i`. -/
def push (f : I → J) : Matrix J I ℝ :=
  Matrix.of fun y x => if f x = y then 1 else 0

lemma push_tr_apply [Fintype J] (f : I → J) (v : J → ℝ) (x : I) :
    ((push f)ᵀ *ᵥ v) x = v (f x) := by
  simp [mulVec_apply,dotProduct,push]

lemma push_apply [Fintype I] (e : I ≃ J) (v : I → ℝ) (x : J) :
    (push e *ᵥ v) x = v (e.symm x) := by
  simp [mulVec_apply,dotProduct,push,← e.eq_symm_apply]

lemma push_mul [Fintype J] (f : I → J) (g : J → K) :
    push g * push f = push (g ∘ f) := by
  ext i j
  simp [Matrix.mul_apply,push]

lemma push_gram [Fintype J] [DecidableEq I] {f : I → J} (hf : Function.Injective f) :
    (push f)ᵀ * push f = 1 := by
  ext i j
  simp [Matrix.mul_apply,push,Matrix.one_apply,Function.swap,hf.eq_iff]

lemma push_small [Fintype I] [Fintype J] {f : I → J} (hf : Function.Injective f) :
    Small (push f) := by
  intro v
  rw [← quad_gram,push_gram hf,quad_one]

lemma push_mulVec_dot [Fintype I] [Fintype J] {f : I → J} (hf : Function.Injective f)
    (v w : I → ℝ) : (push f *ᵥ v) ⬝ᵥ (push f *ᵥ w) = v ⬝ᵥ w := by
  rw [mv_dot,mulVec_mulVec,push_gram hf,one_mulVec]

lemma push_tr [Fintype J] (f : I → J) (v : J → ℝ) :
    (push f)ᵀ *ᵥ v = v ∘ f := funext (push_tr_apply _ _)

lemma push_perm (e : I ≃ J) : (push e)ᵀ = push e.symm := by
  ext i j
  simp only [push,transpose_apply,of_apply,← e.eq_symm_apply,eq_comm]

lemma push_mul_apply [Fintype I] (e : I ≃ J) (M : Matrix I K ℝ) (j : J) (k : K) :
    (push e * M) j k = M (e.symm j) k := push_apply e (M.col k) j

lemma mul_push_apply [Fintype J] (f : I → J) (M : Matrix K J ℝ) (k : K) (i : I) :
    (M * push f) k i = M k (f i) := by simp [push,Matrix.mul_apply]

/-- An orthogonal projector on tensors, formed by averaging over all permutations of slots. -/
def symm (W A : Type) [Fintype A] [DecidableEq A] : Mat (A → W) :=
  (Fintype.card (Equiv.Perm A) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm A, (push (fun x : A → W => x ∘ σ))ᵀ

variable [Fintype A] [DecidableEq A] [Fintype W]

lemma symm_apply (v : (A → W) → ℝ) (x : A → W) :
    (symm W A *ᵥ v) x =
      (Fintype.card (Equiv.Perm A) : ℝ)⁻¹ * ∑ σ : Equiv.Perm A, v (x ∘ σ) := by
  simp only [symm,smul_mulVec,sum_mulVec,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,push_tr_apply]

lemma symm_invariant (v : (A → W) → ℝ) (x : A → W) (σ : Equiv.Perm A) :
    (symm W A *ᵥ v) (x ∘ σ) = (symm W A *ᵥ v) x := by
  simp only [symm_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => v (x ∘ τ))

lemma symm_fixed {v : (A → W) → ℝ} (h : ∀ x (σ : Equiv.Perm A), v (x ∘ σ) = v x) :
    symm W A *ᵥ v = v := by
  ext x
  simp only [symm_apply,h,sum_const,card_univ,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by positivity)]

lemma symm_idem : symm W A * symm W A = symm W A := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec]
  exact symm_fixed (symm_invariant _)

omit [Fintype W] in
lemma symm_tr : (symm W A)ᵀ = symm W A := by
  rw [symm,transpose_smul,transpose_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  rw [transpose_transpose]
  let e := Equiv.arrowCongr (σ : A ≃ A) (Equiv.refl W)
  change push e.symm = (push e)ᵀ
  exact (push_perm _).symm

lemma symm_small : Small (symm W A) := small_of_projection symm_tr symm_idem

lemma symm_precomp (v : (A → W) → ℝ) (σ : Equiv.Perm A) :
    symm W A *ᵥ (fun x => v (x ∘ σ)) = symm W A *ᵥ v := by
  ext x
  simp only [symm_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ => v (x ∘ τ))

lemma symm_dot (v w : (A → W) → ℝ) :
    (symm W A *ᵥ v) ⬝ᵥ (symm W A *ᵥ w) = v ⬝ᵥ (symm W A *ᵥ w) := by
  rw [dotProduct_comm,mv_dot,symm_tr,mulVec_mulVec,symm_idem,dotProduct_comm]

end LogRank.ScaleAlgebra
