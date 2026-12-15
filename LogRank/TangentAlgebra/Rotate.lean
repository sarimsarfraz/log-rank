module

public import LogRank.TangentAlgebra.Loss

/-!
# Permuting rows in the Frobenius pairing
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel

variable {I J K L : Type}

/-- A permutation of the rows. -/
def rotate (e : Equiv.Perm I) (X : Matrix I J ℝ) := via e (Equiv.refl _) X

lemma rotate_apply (e : Equiv.Perm I) (X : Matrix I J ℝ) (i : I) (j : J) :
    rotate e X i j = X (e i) j := rfl

lemma rotate_eq {e : Equiv.Perm I} {X : Matrix I J ℝ} (h : ∀ i j, X (e i) j = X i j) :
    rotate e X = X := Matrix.ext h

lemma rotate_sub (e : Equiv.Perm I) (X Y : Matrix I J ℝ) :
    rotate e (X-Y) = rotate e X - rotate e Y := rfl

lemma rotate_scale (e : Equiv.Perm I) (s : ℝ) (X : Matrix I J ℝ) :
    rotate e (s • X) = s • rotate e X := rfl

lemma rotate_mul [Fintype J] (e : Equiv.Perm I) (X : Matrix I J ℝ) (Y : Matrix J K ℝ) :
    rotate e (X*Y) = rotate e X * Y := rfl

lemma rotate_left [Fintype I] (e : Equiv.Perm I) (A : Mat I) (X : Matrix I J ℝ) :
    rotate e (A*X) = pull e A * rotate e X := by
  ext i j
  simp only [rotate_apply,Matrix.mul_apply,pull_apply]
  exact (Equiv.sum_comp e (fun k => A (e i) k * X k j)).symm

lemma rotate_cogram [Fintype J] (e : Equiv.Perm I) (X : Matrix I J ℝ) :
    rotate e X * (rotate e X)ᵀ = pull e (X*Xᵀ) := rfl

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma rotate_norm (e : Equiv.Perm I) (X : Matrix I J ℝ) :
    fnorm (rotate e X) = fnorm X := fnorm_via e (Equiv.refl _) _

lemma ip_kronecker (A B : Matrix I J ℝ) (C D : Matrix K L ℝ) :
    ip (A ⊗ₖ C) (B ⊗ₖ D) = ip A B * ip C D := by
  rw [ip,ip,ip,kron_trans,← mul_kronecker_mul,trace_kronecker]

lemma rotate_error (e : Equiv.Perm I) (X Y : Matrix I J ℝ) :
    |ip X (rotate e X) - ip Y (rotate e Y)| ≤
      fnorm (X-Y) * (fnorm X + fnorm Y) := by
  rw [show ip X (rotate e X) - ip Y (rotate e Y) =
      ip (X-Y) (rotate e X) + ip Y (rotate e (X-Y)) by
        rw [ip_sub,rotate_sub,ip_sub_right]; ring]
  refine (abs_add_le _ _).trans ((add_le_add (ip_bound _ _) (ip_bound _ _)).trans_eq ?_)
  rw [rotate_norm,rotate_norm]
  ring

lemma root_cost [DecidableEq I] {P : Mat I} (hp : P.PosSemidef) (X : Matrix I J ℝ) :
    fnorm (root hp * X)^2 = ip P (X*Xᵀ) := by
  rw [fnorm_sq,← ip_self,ip_adjoint,← Matrix.mul_assoc,root_gram,ip_comm P,ip_cogram]

lemma root_pair [DecidableEq I] {P : Mat I} (hp : P.PosSemidef)
    (X Y : Matrix I J ℝ) :
    ip (P * X) Y = ip (root hp * X) (root hp * Y) := by
  rw [ip_adjoint (root hp),← Matrix.mul_assoc,root_gram,ip_adjoint,symm_of_psd hp]

lemma rotate_bound {M b : ℝ} (e : Equiv.Perm I) {P : Mat I} (hp : P.PosSemidef)
    (X : Matrix I J ℝ) {Y : Matrix K J ℝ} (hM : 0 ≤ M) (hy : Op Y (√M))
    (hx : ip P (X*Xᵀ) ≤ 1) (hb : 0 ≤ b)
    (he : ip P (pull e (X*Xᵀ)) ≤ b^2) :
    |ip (P*X*Yᵀ) (rotate e (X*Yᵀ))| ≤ M*b := by
  have h₁ : fnorm (root hp * X) ≤ 1 := by
    apply real_square_of_square_le zero_le_one
    rwa [root_cost,one_pow]
  have h₂ : fnorm (root hp * rotate e X) ≤ b := by
    apply real_square_of_square_le hb
    rwa [root_cost,rotate_cogram]
  rw [rotate_mul,Matrix.mul_assoc,root_pair hp,← Matrix.mul_assoc,
    ← Matrix.mul_assoc (root hp) (rotate e X)]
  refine (ip_bound _ _).trans ?_
  have hu := (op_fnorm_right hy.transpose _).trans (mul_le_mul_of_nonneg_left h₁ hy.nn)
  have hv := (op_fnorm_right hy.transpose _).trans (mul_le_mul_of_nonneg_left h₂ hy.nn)
  exact (mul_le_mul hu hv (fnorm_nn _) (by positivity)).trans_eq (by
    rw [mul_one,← mul_assoc,mul_self_sqrt hM])

lemma rotate_commute [DecidableEq I] (e : Equiv.Perm I) {P : Mat I}
    (hp : P.PosSemidef) (he : pull e P = P) (X : Matrix I J ℝ) :
    ip (P*X) (rotate e X) = ip (root hp * X) (rotate e (root hp * X)) := by
  have ht : pull e (root hp) = root hp := by
    apply square_unique (pull_psd _ (root_psd _)) (root_psd _)
    rw [← pull_mul,root_mul,he]
  rw [rotate_left,ht,root_pair hp]

lemma tensor_root [DecidableEq I] [DecidableEq J] [DecidableEq (I × J)]
    {P : Mat I} {Q : Mat J} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    root (kron_psd hp hq) = root hp ⊗ₖ root hq := by
  apply square_unique (root_psd _) (kron_psd (root_psd _) (root_psd _))
  rw [root_mul,← mul_kronecker_mul,root_mul,root_mul]

end LogRank.TangentAlgebra

