module

public import LogRank.ScaleAlgebra.Action

/-!
# Realignment of matrices across a cut
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L U V W T : Type}

/-- Move the second row index to the column and the first column index to the row. -/
def realign (X : Matrix (I × U) (J × V) ℝ) : Matrix (I × J) (U × V) ℝ :=
  Matrix.of fun p q => X (p.1,q.1) (p.2,q.2)

lemma realign_apply (X : Matrix (I × U) (J × V) ℝ) (i : I) (j : J) (u : U) (v : V) :
    realign X (i,j) (u,v) = X (i,u) (j,v) := rfl

lemma realign_invol (X : Matrix (I × U) (J × V) ℝ) :
    realign (realign X) = X := rfl

lemma realign_sub (X Y : Matrix (I × U) (J × V) ℝ) :
    realign (X - Y) = realign X - realign Y := rfl

lemma realign_smul (a : ℝ) (X : Matrix (I × U) (J × V) ℝ) :
    realign (a • X) = a • realign X := rfl

variable [Fintype I] [Fintype J] [Fintype U] [Fintype V]

lemma ip_realign (X Y : Matrix (I × U) (J × V) ℝ) :
    ip (realign X) (realign Y) = ip X Y := by
  simp only [ip_sum,Fintype.sum_prod_type,realign_apply]
  exact sum_congr rfl fun _ _ => sum_comm

lemma hs2_realign (X : Matrix (I × U) (J × V) ℝ) : hs2 (realign X) = hs2 X := by
  rw [← ip_self,ip_realign,ip_self]

lemma realign_act (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (A : Matrix W U ℝ) (B : Matrix T V ℝ) (X : Matrix (I × U) (J × V) ℝ) :
    realign (act (P ⊗ₖ A) (Q ⊗ₖ B) X) = act (P ⊗ₖ Q) (A ⊗ₖ B) (realign X) := by
  ext ⟨k,l⟩ ⟨w,t⟩
  simp only [act,realign_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    transpose_apply,kron_entry,Finset.sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
  ring

/-- Tracing the auxiliary factors against the specified weights. -/
def density (G : Matrix (I × U) (J × V) ℝ) (A : Mat U) (B : Mat V) : Mat (I × J) :=
  act (realign G) (realign G) (A ⊗ₖ B)

omit [Fintype I] [Fintype J] in
lemma density_psd (G : Matrix (I × U) (J × V) ℝ) {A : Mat U} {B : Mat V}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : (density G A B).PosSemidef :=
  tr_congr _ (kron_psd ha hb)

lemma probe_density (G : Matrix (I × U) (J × V) ℝ)
    (A : Mat U) (B : Mat V) (X : Mat I) (Y : Mat J) :
    probe (density G A B) X Y = energy G (X ⊗ₖ A) (Y ⊗ₖ B) := by
  rw [energy,← ip_realign,realign_act,← energy,energy_flip,probe,density,ip_comm]

omit [Fintype I] [Fintype J] in
lemma density_sq (G : Matrix (I × U) (J × V) ℝ) (A : Mat U) (B : Mat V) :
    (realign G * (A ⊗ₖ B)ᵀ) * (realign G * (A ⊗ₖ B)ᵀ)ᵀ = density G (Aᵀ * A) (Bᵀ * B) := by
  rw [density,act,transpose_mul,transpose_transpose,mul_kronecker_mul,← kron_trans]
  simp only [Matrix.mul_assoc]

/-- Tensor two matrices and put corresponding slots of the two factors together. -/
def interleave (X : Matrix (I × U) (J × V) ℝ) (Y : Matrix (K × W) (L × T) ℝ) :
    Matrix ((I × K) × (U × W)) ((J × L) × (V × T)) ℝ :=
  (X ⊗ₖ Y).submatrix (Equiv.prodProdProdComm _ _ _ _) (Equiv.prodProdProdComm _ _ _ _)

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
lemma realign_interleave (X : Matrix (I × U) (J × V) ℝ) (Y : Matrix (K × W) (L × T) ℝ) :
    realign (interleave X Y) = interleave (realign X) (realign Y) := rfl

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
lemma interleave_tr (X : Matrix (I × U) (J × V) ℝ) (Y : Matrix (K × W) (L × T) ℝ) :
    (interleave X Y)ᵀ = interleave Xᵀ Yᵀ := rfl

omit [Fintype I] [Fintype U] in
lemma interleave_mul {I' J' K' L' : Type} [Fintype L] [Fintype T]
    (X : Matrix (I × U) (J × V) ℝ) (Y : Matrix (K × W) (L × T) ℝ)
    (P : Matrix (J × V) (I' × J') ℝ) (Q : Matrix (L × T) (K' × L') ℝ) :
    interleave X Y * interleave P Q = interleave (X * P) (Y * Q) := by
  rw [interleave,interleave,interleave,Matrix.submatrix_mul_equiv,mul_kronecker_mul]

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
lemma interleave_kron (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (A : Matrix W U ℝ) (B : Matrix T V ℝ) :
    interleave (P ⊗ₖ A) (Q ⊗ₖ B) = ((P ⊗ₖ Q) ⊗ₖ (A ⊗ₖ B)) := by
  ext i j
  simp only [interleave,Matrix.submatrix_apply,Equiv.prodProdProdComm_apply,kron_entry]
  ring

omit [Fintype I] [Fintype J] in
lemma interleave_ptr [Fintype W] (X : Mat (U × I)) (Y : Mat (W × J)) :
    ptr (interleave X Y) = ptr X ⊗ₖ ptr Y := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [ptr,of_apply,Fintype.sum_prod_type,interleave,Matrix.submatrix_apply,
    Equiv.prodProdProdComm_apply,kron_entry]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
lemma interleave_turn (X : Mat (I × U)) (Y : Mat (J × V)) :
    turn (interleave X Y) = interleave (turn X) (turn Y) := rfl

end LogRank.ScaleAlgebra
