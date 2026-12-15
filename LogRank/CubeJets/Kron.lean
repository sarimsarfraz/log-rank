module

public import LogRank.CubeJets.Tensor

/-!
# Tensor contractions and the Frobenius pairing
-/

@[expose] public section
noncomputable section
namespace LogRank.CubeJets
open SongZhang SongZhang.Gram PowersEntropy Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {V W E F I J : Type}

def asMat (x : E × F → ℝ) : Matrix E F ℝ := Matrix.of fun i j => x (i,j)

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

lemma asMat_cost (x : E × F → ℝ) : hs2 (asMat x) = x ⬝ᵥ x := by
  simp only [hs2,asMat,of_apply,dot_sq,Fintype.sum_prod_type]

omit [Fintype V] [Fintype W] in
lemma asMat_mul (A : Matrix V E ℝ) (B : Matrix W F ℝ) (x : E × F → ℝ) :
    asMat ((A ⊗ₖ B) *ᵥ x) = A * asMat x * Bᵀ := by
  ext i j
  simp only [asMat,of_apply,mulVec_apply,dotProduct,Fintype.sum_prod_type,
    Matrix.row_apply,kron_entry,Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma small_kron {A : Matrix V E ℝ} {B : Matrix W F ℝ}
    (ha : Small A) (hb : Small B) : Small (A ⊗ₖ B) := by
  intro x
  rw [← asMat_cost,← asMat_cost,asMat_mul]
  exact (hb.transpose.hs_right _).trans (ha.hs_left _)

def ip (A B : Matrix V E ℝ) := (Aᵀ * B).trace

lemma ip_sum (A B : Matrix V E ℝ) :
    ip A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [ip,trace,diag_apply,Matrix.mul_apply,transpose_apply]
  rw [sum_comm]

lemma ip_comm (A B : Matrix V E ℝ) : ip A B = ip B A := by
  rw [ip,ip,← trace_transpose,transpose_mul,transpose_transpose]

lemma ip_self (A : Matrix V E ℝ) : ip A A = hs2 A := (hs2_tr _).symm

lemma ip_add (A B C : Matrix V E ℝ) : ip (A+B) C = ip A C + ip B C := by
  rw [ip,ip,ip,transpose_add,Matrix.add_mul,trace_add]

lemma ip_sub (A B C : Matrix V E ℝ) : ip (A-B) C = ip A C - ip B C := by
  rw [ip,ip,ip,transpose_sub,Matrix.sub_mul,trace_sub]

lemma ip_sub_right (A B C : Matrix V E ℝ) : ip A (B-C) = ip A B - ip A C := by
  rw [ip,ip,ip,Matrix.mul_sub,trace_sub]

lemma ip_adjoint (A : Matrix V W ℝ) (B : Matrix W E ℝ) (C : Matrix V E ℝ) :
    ip (A * B) C = ip B (Aᵀ * C) := by
  rw [ip,ip,transpose_mul,Matrix.mul_assoc]

lemma ip_sym (A B : Matrix (Two V) E ℝ) :
    ip (sym A) B = ip A (sym B) := by
  rw [ip_sum,ip_sum]
  simp only [Fintype.sum_prod_type,sym,of_apply,Prod.swap_prod_mk,
    add_div,add_mul,mul_add,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma sym_cost (A : Matrix (Two V) E ℝ) :
    hs2 (sym A) ≤ hs2 A := by
  have h := hs2_cs (sym A) A
  change ip (sym A) A ^ 2 ≤ _ at h
  have he : ip (sym A) A = hs2 (sym A) := by
    rw [← ip_self,← ip_sym,sym_sym]
  rw [he] at h
  nlinarith [hs2_nn A]

lemma sym_kron_pair (A B : Matrix V E ℝ) :
    2 * ip (sym (A ⊗ₖ A)) (B ⊗ₖ B) =
      (Aᵀ * B).trace ^ 2 + ((Aᵀ * B) * (Aᵀ * B)).trace := by
  have hcol (i j : E) :
      2 * (sym (A ⊗ₖ A)).col (i,j) ⬝ᵥ (B ⊗ₖ B).col (i,j) =
        (Aᵀ * B) i i * (Aᵀ * B) j j + (Aᵀ * B) j i * (Aᵀ * B) i j := by
    rw [gram_dot,gram_dot,gram_dot,gram_dot,← prod_dot,← prod_dot]
    simp only [dotProduct,Matrix.col_apply,sym,of_apply,
      kron_entry,prodVec,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun ⟨_,_⟩ _ => ?_
    simp only [Prod.swap_prod_mk]
    ring
  rw [ip]
  simp only [trace,diag_apply,Fintype.sum_prod_type,gram_dot,sq]
  rw [sum_mul]
  simp only [mul_sum,Matrix.mul_apply,transpose_apply]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hcol,mul_comm ((Aᵀ * B) j i),← mul_sum]
  rfl

end LogRank.CubeJets
