module

public import LogRank.ScaleAlgebra.DualCut

/-!
# Left and right changes of coordinates on rectangular matrices
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L M N U V : Type}

/-- Apply two operators to the two sets of tensor indices. -/
def act [Fintype I] [Fintype J] (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (X : Matrix I J ℝ) : Matrix K L ℝ := P * X * Qᵀ

/-- Squared length with positive weights on the two sets of indices. -/
def energy [Fintype I] [Fintype J] (X : Matrix I J ℝ) (P : Mat I) (Q : Mat J) :=
  ip X (act P Q X)

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma act_one [DecidableEq I] [DecidableEq J] (X : Matrix I J ℝ) : act 1 1 X = X := by
  rw [act,transpose_one,Matrix.one_mul,Matrix.mul_one]

lemma act_comp (P : Matrix M K ℝ) (Q : Matrix N L ℝ)
    (A : Matrix K I ℝ) (B : Matrix L J ℝ) (X : Matrix I J ℝ) :
    act P Q (act A B X) = act (P * A) (Q * B) X := by
  simp only [act,transpose_mul,Matrix.mul_assoc]

omit [Fintype K] [Fintype L] in
lemma act_tr (P : Matrix K I ℝ) (Q : Matrix L J ℝ) (X : Matrix I J ℝ) :
    (act P Q X)ᵀ = act Q P Xᵀ := by
  rw [act,act,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]

lemma act_adjoint (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (X : Matrix I J ℝ) (Y : Matrix K L ℝ) :
    ip (act P Q X) Y = ip X (act Pᵀ Qᵀ Y) := by
  rw [ip,act_tr,act,act,ip,transpose_transpose,Matrix.mul_assoc,
    Matrix.mul_assoc Q,trace_mul_comm Q]
  simp only [Matrix.mul_assoc]

lemma act_pair (P A : Matrix K I ℝ) (Q B : Matrix L J ℝ) (X Y : Matrix I J ℝ) :
    ip (act P Q X) (act A B Y) = ip X (act (Pᵀ * A) (Qᵀ * B) Y) := by
  rw [act_adjoint,act_comp]

lemma act_norm (P : Matrix K I ℝ) (Q : Matrix L J ℝ) (X : Matrix I J ℝ) :
    hs2 (act P Q X) = energy X (Pᵀ * P) (Qᵀ * Q) := by
  rw [← ip_self,act_pair,energy]

omit [Fintype K] [Fintype L] in
lemma act_smul (a b : ℝ) (P : Matrix K I ℝ) (Q : Matrix L J ℝ) (X : Matrix I J ℝ) :
    act (a • P) (b • Q) X = (a * b) • act P Q X := by
  rw [act,act,transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

omit [Fintype K] [Fintype L] in
lemma act_scale (a : ℝ) (P : Matrix K I ℝ) (Q : Matrix L J ℝ) (X : Matrix I J ℝ) :
    act P Q (a • X) = a • act P Q X := by
  rw [act,act,Matrix.mul_smul,Matrix.smul_mul]

lemma energy_scale (X : Matrix I J ℝ) (P : Mat I) (Q : Mat J) (a b : ℝ) :
    energy X (a • P) (b • Q) = a * b * energy X P Q := by
  rw [energy,energy,act_smul,ip_smul_right]

lemma energy_flip (X : Matrix I J ℝ) (P : Mat I) (Q : Mat J) :
    energy X P Q = ip P (act X X Q) := by
  rw [energy,act,act,ip_comm X,ip,ip,transpose_mul,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Q,Matrix.mul_assoc,trace_mul_comm Xᵀ]
  simp only [Matrix.mul_assoc]

lemma energy_tr (X : Matrix I J ℝ) (P : Mat I) (Q : Mat J) :
    energy Xᵀ Q P = energy X P Q := by
  rw [energy,energy,← act_tr,ip,ip,transpose_transpose,
    ← trace_transpose (X * _),transpose_mul,transpose_transpose,trace_mul_comm]

lemma energy_nonneg (X : Matrix I J ℝ) {P : Mat I} {Q : Mat J}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) : 0 ≤ energy X P Q := by
  rw [energy_flip]
  exact ip_nonneg hp (tr_congr X hq)

lemma energy_mono_left (X : Matrix I J ℝ) {P P' : Mat I} {Q : Mat J}
    (hq : Q.PosSemidef) (he : Dom P P') : energy X P Q ≤ energy X P' Q := by
  have hs : (act X X Q)ᵀ = act X X Q := symm_of_psd (tr_congr X hq)
  rw [energy_flip,energy_flip,ip_comm,ip_comm P',ip,ip,hs,trace_mul_comm,trace_mul_comm _ P']
  exact he.pair (tr_congr X hq)

lemma energy_mono (X : Matrix I J ℝ) {P P' : Mat I} {Q Q' : Mat J}
    (hp : P'.PosSemidef) (hq : Q.PosSemidef) (he : Dom P P') (hf : Dom Q Q') :
    energy X P Q ≤ energy X P' Q' := by
  refine (energy_mono_left X hq he).trans ?_
  rw [← energy_tr,← energy_tr X P' Q']
  exact energy_mono_left Xᵀ hp hf

lemma act_kron (P : Matrix M I ℝ) (Q : Matrix N J ℝ) (A : Matrix U K ℝ)
    (B : Matrix V L ℝ) (X : Matrix I J ℝ) (Y : Matrix K L ℝ) :
    act (P ⊗ₖ A) (Q ⊗ₖ B) (X ⊗ₖ Y) = act P Q X ⊗ₖ act A B Y := by
  simp only [act,mul_kronecker_mul,kron_trans]

lemma energy_kron (X : Matrix I J ℝ) (Y : Matrix K L ℝ)
    (P : Mat I) (Q : Mat J) (A : Mat K) (B : Mat L) :
    energy (X ⊗ₖ Y) (P ⊗ₖ A) (Q ⊗ₖ B) = energy X P Q * energy Y A B := by
  simp only [energy,act_kron,ip,kron_trans,← mul_kronecker_mul,trace_kronecker]

end LogRank.ScaleAlgebra
