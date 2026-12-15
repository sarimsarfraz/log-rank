module

public import LogRank.ScaleAffine.Interface

/-!
# Elementary identities for polynomial and real products
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix


open Function

variable {I J Z W X U D V : Type} [Fintype I] [Fintype J] [Fintype W]
  {f : I → Z → MvPolynomial W ℝ} {g : J → Z → MvPolynomial W ℝ}

lemma productMat_transpose (f : I → Z → MvPolynomial W ℝ)
    (g : J → Z → MvPolynomial W ℝ) : (productMat f g)ᵀ = productMat g f := by
  ext
  exact inner_comm _ _

lemma productMat_rename [Fintype U] (f : I → Z → MvPolynomial W ℝ)
    (g : J → Z → MvPolynomial W ℝ) :
    productMat (fun i z => rename (Sum.inl : W → W ⊕ U) (f i z))
      (fun j z => rename Sum.inl (g j z)) = productMat f g := by
  ext
  simp only [productMat,of_apply,← map_prod,inner_rename_inl]

variable [Fintype Z] [DecidableEq I] [DecidableEq J]
  (A : Matrix (J → Z) (I → Z) ℝ) (f : I → Z → MvPolynomial W ℝ)
  (g : J → Z → MvPolynomial W ℝ)

lemma test_transpose : test Aᵀ g f = test A f g := by
  rw [test,test,sum_comm,← productMat_transpose]
  simp only [transpose_apply]

lemma test_rename [Fintype U] :
    test A (fun i z => rename (Sum.inl : W → W ⊕ U) (f i z))
      (fun j z => rename Sum.inl (g j z)) = test A f g := by
  rw [test,test,productMat_rename]

lemma observed_transpose [Fintype X] [Fintype V] (ν : Law X) (H : Fields D V X Z)
    (s : I → Role D V) (t : J → Role D V) :
    observed ν H Aᵀ t s = observed ν H A s t := by
  unfold observed
  congr 1
  funext x
  rw [mv_dot,dotProduct_comm,transpose_transpose]

omit [Fintype Z] [Fintype W] in
lemma update_prod {α K : Type} [CommMonoid K] (v : I → α) (e : α → Z → K)
    (z : I → Z) (i : I) (u : α) :
    (∏ k, e (update v i u k) (z k)) = e u (z i) * ∏ k ∈ univ.erase i, e (v k) (z k) := by
  rw [← mul_prod_erase univ _ (mem_univ i),update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]

omit [Fintype Z] [DecidableEq J] in
lemma productMat_add_left (i : I) (p q : Z → MvPolynomial W ℝ) :
    productMat (update f i (p + q)) g =
      productMat (update f i p) g + productMat (update f i q) g := by
  ext a b
  have hh := update_prod f id a i
  simp only [productMat,of_apply,Matrix.add_apply]
  simp only [id_eq] at hh
  rw [hh,hh,hh,Pi.add_apply,add_mul,ScaleFock.inner_add_left]

lemma test_add_left (i : I) (p q : Z → MvPolynomial W ℝ) :
    test A (update f i (p + q)) g = test A (update f i p) g + test A (update f i q) g := by
  simp only [test,productMat_add_left,Matrix.add_apply,mul_add,sum_add_distrib]

lemma test_add_right (j : J) (p q : Z → MvPolynomial W ℝ) :
    test A f (update g j (p + q)) = test A f (update g j p) + test A f (update g j q) := by
  rw [← test_transpose, test_add_left,test_transpose,test_transpose]

lemma test_sub_left (i : I) (p q : Z → MvPolynomial W ℝ) :
    test A (update f i (p - q)) g = test A (update f i p) g - test A (update f i q) g := by
  rw [eq_sub_iff_add_eq,← test_add_left,sub_add_cancel]

lemma test_sub_right (j : J) (p q : Z → MvPolynomial W ℝ) :
    test A f (update g j (p - q)) = test A f (update g j p) - test A f (update g j q) := by
  rw [← test_transpose,test_sub_left,test_transpose,test_transpose]

lemma test_scale_left (i : I) (r : ℝ) (p : Z → MvPolynomial W ℝ) :
    test A (update f i (r • p)) g = r * test A (update f i p) g := by
  simp only [test,productMat,of_apply,Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hh := update_prod f id a i
  simp only [id_eq] at hh
  rw [hh,hh,Pi.smul_apply,MvPolynomial.smul_eq_C_mul,mul_assoc,inner_scale_left,mul_left_comm]

lemma test_scale_right (j : J) (r : ℝ) (p : Z → MvPolynomial W ℝ) :
    test A f (update g j (r • p)) = r * test A f (update g j p) := by
  rw [← test_transpose,test_scale_left,test_transpose]

end LogRank.ScaleAffine
