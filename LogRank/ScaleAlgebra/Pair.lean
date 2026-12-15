module

public import LogRank.ScaleAlgebra.Ball
public import LogRank.PowersEntropy.DPI.Partial

/-!
# Positive bilinear forms obtained by tracing tensor products
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker ComplexOrder

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma kron_psd {A : Mat I} {B : Mat J} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  have h := gram_psd (root ha ⊗ₖ root hb)
  rwa [kron_trans,← mul_kronecker_mul,root_gram,root_gram] at h

lemma kron_pd {A : Mat I} {B : Mat J} (ha : A.PosDef) (hb : B.PosDef) :
    (A ⊗ₖ B).PosDef := by
  refine (kron_psd ha.posSemidef hb.posSemidef).posDef_iff_isUnit.mpr ?_
  refine isUnit_iff_exists_inv.mpr ⟨A⁻¹ ⊗ₖ B⁻¹,?_⟩
  rw [← mul_kronecker_mul,right_inv ha,right_inv hb,one_kronecker_one]

lemma kron_dom {A C : Mat I} {B D : Mat J} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hd : D.PosSemidef)
    (he : Dom A C) (hf : Dom B D) : Dom (A ⊗ₖ B) (C ⊗ₖ D) := by
  apply Dom.of_psd
  have h := (kron_psd (he.psd (symm_of_psd ha) (symm_of_psd hc)) hd).add
    (kron_psd ha (hf.psd (symm_of_psd hb) (symm_of_psd hd)))
  convert h using 1
  ext i j
  simp only [kron_entry,Matrix.sub_apply,Matrix.add_apply]
  ring

/-- Switch the tensor factors. -/
def turn (R : Mat (I × J)) : Mat (J × I) := R.submatrix Prod.swap Prod.swap

omit [Fintype I] [Fintype J] in
lemma turn_turn (R : Mat (I × J)) : turn (turn R) = R := rfl

omit [Fintype I] [Fintype J] in
lemma turn_psd {R : Mat (I × J)} (h : R.PosSemidef) : (turn R).PosSemidef := h.submatrix _

/-- The trace pairing, with no transpose needed for real symmetric densities. -/
def probe (R : Mat (I × J)) (X : Mat I) (Y : Mat J) : ℝ := ip R (X ⊗ₖ Y)

lemma probe_nonneg {R : Mat (I × J)} (hr : R.PosSemidef)
    {X : Mat I} {Y : Mat J} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ probe R X Y := ip_nonneg hr (kron_psd hx hy)

lemma probe_comm (R : Mat (I × J)) (X : Mat I) (Y : Mat J) :
    probe R X Y = probe (turn R) Y X := by
  simp only [probe,ip_sum]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun q => ?_
  simp only [kron_entry,turn,Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap_swap]
  rw [mul_comm (X _ _)]
  rfl

lemma probe_val (R : Mat (I × J)) (X : Mat I) (Y : Mat J) :
    probe R X Y = ∑ i, ∑ j, ∑ k, ∑ l, R (i,k) (j,l) * (X i j * Y k l) := by
  simp only [probe,ip_sum,Fintype.sum_prod_type,kron_entry]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

/-- Riesz representative of one side of the trace pairing. -/
def response (R : Mat (I × J)) (Y : Mat J) : Mat I :=
  Matrix.of fun i j => ∑ k, ∑ l, R (i,k) (j,l) * Y k l

lemma probe_response (R : Mat (I × J)) (X : Mat I) (Y : Mat J) :
    probe R X Y = ip X (response R Y) := by
  simp only [probe_val,ip_sum,response,of_apply,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  ring

lemma probe_response_right (R : Mat (I × J)) (X : Mat I) (Y : Mat J) :
    probe R X Y = ip Y (response (turn R) X) := by
  rw [probe_comm,probe_response]

lemma response_psd {R : Mat (I × J)} (hr : R.PosSemidef)
    {Y : Mat J} (hy : Y.PosSemidef) : (response R Y).PosSemidef := by
  apply psd_of_quad
  · ext i j
    simp only [response,transpose_apply,of_apply]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [← Matrix.transpose_apply R,← Matrix.transpose_apply Y,
      symm_of_psd hr,symm_of_psd hy]
  · intro v
    have h := probe_nonneg hr (posSemidef_projector v) hy
    rwa [probe_response,ip,symm_of_psd (posSemidef_projector v),
      trace_mul_comm,← quad_trace] at h

omit [Fintype I] in
lemma response_one [DecidableEq J] (R : Mat (I × J)) :
    response R 1 = ptr (turn R) := by
  ext i j
  simp [response,Matrix.one_apply,ptr,turn]

lemma probe_one [DecidableEq J] (R : Mat (I × J)) (X : Mat I) :
    probe R X 1 = ip X (ptr (turn R)) := by rw [probe_response,response_one]

lemma probe_one_left [DecidableEq I] (R : Mat (I × J)) (Y : Mat J) :
    probe R 1 Y = ip Y (ptr R) := by rw [probe_comm,probe_one,turn_turn]

lemma probe_smul (R : Mat (I × J)) (X : Mat I) (Y : Mat J) (a b : ℝ) :
    probe R (a • X) (b • Y) = a * (b * probe R X Y) := by
  rw [probe,smul_kronecker,kronecker_smul,ip_smul_right,ip_smul_right,probe]

lemma probe_continuous (R : Mat (I × J)) :
    Continuous (fun p : Mat I × Mat J => probe R p.1 p.2) := by
  simp only [probe_val]
  fun_prop

lemma probe_compress (R : Mat (I × J)) (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (X : Mat K) (Y : Mat L) :
    probe ((P ⊗ₖ Q) * R * (P ⊗ₖ Q)ᵀ) X Y =
      probe R (Pᵀ * X * P) (Qᵀ * Y * Q) := by
  rw [probe,probe,ip,ip,transpose_mul,transpose_transpose,transpose_mul,
    mul_kronecker_mul,mul_kronecker_mul,← kron_trans]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (P ⊗ₖ Q)]
  simp only [Matrix.mul_assoc]

lemma probe_mono {R : Mat (I × J)} {A C : Mat I} {B D : Mat J} (hr : R.PosSemidef)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef) (hd : D.PosSemidef)
    (he : Dom A C) (hf : Dom B D) : probe R A B ≤ probe R C D := by
  rw [probe,probe,ip_comm,ip_comm R,ip,ip,symm_of_psd (kron_psd ha hb),
    symm_of_psd (kron_psd hc hd)]
  exact (kron_dom ha hb hc hd he hf).pair hr

end LogRank.ScaleAlgebra
