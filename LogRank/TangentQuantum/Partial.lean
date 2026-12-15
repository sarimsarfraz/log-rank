module
public import LogRank.TangentQuantum.Rms

/-! Partial trace of a matrix over its mark register and the reshaped operator norm. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def marg (A : Mat (U × Y)) : Mat Y :=
  ∑ i, A.submatrix (Prod.mk i) (Prod.mk i)

omit [Fintype Y] in
lemma marg_entry (A : Mat (U × Y)) (i j : Y) :
    marg A i j = ∑ u, A (u,i) (u,j) := by simp [marg, Matrix.sum_apply]

lemma marg_trace (A : Mat (U × Y)) : (marg A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, marg_entry, Fintype.sum_prod_type]
  exact sum_comm

omit [Fintype Y] in
lemma marg_smul (a : ℝ) (A : Mat (U × Y)) : marg (a • A) = a • marg A := by
  ext
  simp only [marg_entry, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

omit [Fintype Y] in
lemma marg_add (A B : Mat (U × Y)) : marg (A+B) = marg A + marg B := by
  ext
  simp only [marg_entry, Matrix.add_apply, sum_add_distrib]

omit [Fintype Y] in
lemma marg_psd {A : Mat (U × Y)} (h : A.PosSemidef) : (marg A).PosSemidef :=
  Matrix.posSemidef_sum _ (fun _ _ => h.submatrix _)

lemma marg_dom {A B : Mat (U × Y)} (h : Dom A B) : Dom (marg A) (marg B) := by
  refine Dom.sum _ fun u _ => ?_
  let D := push (Prod.mk u : Y → U × Y)
  have he (C : Mat (U × Y)) :
      C.submatrix (Prod.mk u) (Prod.mk u) = Dᵀ * C * D := by
    ext i j
    simp [D, push, Matrix.mul_apply, eq_comm]
  rw [he, he]
  exact h.compress D

lemma marg_right [DecidableEq U] (A : Mat (U × Y)) (D : Mat Y) :
    marg (A * ((1 : Mat U) ⊗ₖ D)) = marg A * D := by
  ext i j
  simp only [marg_entry, Matrix.mul_apply, Fintype.sum_prod_type, kron_entry, Matrix.one_apply]
  simp [Finset.sum_mul, ite_mul]
  exact sum_comm

lemma marg_left [DecidableEq U] (A : Mat (U × Y)) (D : Mat Y) :
    marg (((1 : Mat U) ⊗ₖ D) * A) = D * marg A := by
  ext i j
  simp only [marg_entry, Matrix.mul_apply, Fintype.sum_prod_type, kron_entry, Matrix.one_apply]
  simp [Finset.mul_sum, ite_mul]
  exact sum_comm

omit [Fintype Y] in
lemma marg_tilt (A : Matrix (U × Y) E ℝ) :
    marg (A * Aᵀ) = tilt A * (tilt A)ᵀ := by
  ext
  simp [marg_entry, Matrix.mul_apply, tilt, Fintype.sum_prod_type]

omit [Fintype Y] in
lemma tilt_gram (A : Matrix (U × Y) E ℝ) :
    (√(Fintype.card U : ℝ) • tilt A) * (√(Fintype.card U : ℝ) • tilt A)ᵀ =
      (Fintype.card U : ℝ) • marg (A * Aᵀ) := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), marg_tilt]

lemma tilt_of_marg [DecidableEq Y] {A : Matrix (U × Y) E ℝ} {T : ℝ} (ht : 0 ≤ T)
    (h : Dom ((Fintype.card U : ℝ) • marg (A * Aᵀ)) (T^2 • (1 : Mat Y))) :
    Op (√(Fintype.card U : ℝ) • tilt A) T := by
  rw [← tilt_gram] at h
  rw [← transpose_transpose (√(Fintype.card U : ℝ) • tilt A)]
  apply Op.transpose
  refine ⟨ht,fun v => (vnorm_iff (mul_nonneg ht (vnorm_nn v))).mpr ?_⟩
  rw [← quad_gram, transpose_transpose, mul_pow, vnorm_sq, ← quad_one, ← quad_smul]
  exact h v

lemma marg_of_tilt [DecidableEq Y] {A : Matrix (U × Y) E ℝ} {T : ℝ}
    (h : Op (√(Fintype.card U : ℝ) • tilt A) T) :
    Dom ((Fintype.card U : ℝ) • marg (A * Aᵀ)) (T^2 • (1 : Mat Y)) := by
  rw [← tilt_gram]
  intro v
  simpa only [← quad_gram, transpose_transpose, quad_smul, quad_one] using h.transpose.quad v

lemma trace_marg [DecidableEq U] (A : Mat (U × Y)) (D : Mat Y) :
    (A * ((1 : Mat U) ⊗ₖ D)).trace = (marg A * D).trace := by
  rw [← marg_trace, marg_right]

end LogRank.TangentQuantum
