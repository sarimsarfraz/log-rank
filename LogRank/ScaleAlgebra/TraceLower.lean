module

public import LogRank.ScaleAlgebra.Cut

/-!
# Lower bound on the trace of a square across a cut
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- A symmetric summand cannot make the trace of the square more negative
than the squared Frobenius norm of the error. -/
lemma trace_sq_lower (N S : Mat I) (hs : Sᵀ = S) :
    -hs2 (N-S) ≤ (N*N).trace := by
  have he : (N*N).trace = ∑ i, ∑ j, N i j * N j i := rfl
  have hh : hs2 (N-S) = ∑ i, ∑ j, (N i j - S i j)^2 := rfl
  have hk : hs2 (N-S) = ∑ i, ∑ j, (N j i - S i j)^2 := by
    rw [hh,sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← transpose_apply S i j,hs]
  have ht : 0 ≤ hs2 (N-S) + hs2 (N-S) + 2*(N*N).trace := by
    conv_rhs => lhs; lhs; rw [hh]
    conv_rhs => lhs; rhs; rw [hk]
    rw [he]
    simp only [Finset.mul_sum,← sum_add_distrib]
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    nlinarith [sq_nonneg (N i j + N j i - S i j),sq_nonneg (S i j)]
  linarith

lemma sq_contraction {D : Matrix I J ℝ} {B : Mat J} {ε : ℝ} (hb : B.PosSemidef)
    (h : ∀ (x : I → ℝ) (y : J → ℝ),
      (x ⬝ᵥ (D *ᵥ y))^2 ≤ ε^2 * (x ⬝ᵥ x) * quad B y) (y : J → ℝ) :
    (D *ᵥ y) ⬝ᵥ (D *ᵥ y) ≤ ε^2 * quad B y := by
  have ht := h (D *ᵥ y) y
  by_contra! h'
  have hh := mul_nonneg (sq_nonneg ε) (quad_nonneg hb y)
  nlinarith [mul_lt_mul_of_pos_right h' (hh.trans_lt h')]

lemma hs_contraction {D : Matrix I J ℝ} {B : Mat J} {ε : ℝ} (hb : B.PosSemidef)
    (h : ∀ (x : I → ℝ) (y : J → ℝ),
      (x ⬝ᵥ (D *ᵥ y))^2 ≤ ε^2 * (x ⬝ᵥ x) * quad B y) (Y : Matrix J K ℝ) :
    hs2 (D * Y) ≤ ε^2 * (Yᵀ * B * Y).trace := by
  rw [hs2_cols,trace,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [diag_apply,gram_entry,col_mul]
  exact sq_contraction hb h _

variable [DecidableEq I]
variable {A : Mat I} {B : Mat J} {G M : Matrix I J ℝ} {ε : ℝ}

lemma local_error (ha : A.PosDef) (hb : B.PosSemidef)
    (h : ∀ (x : I → ℝ) (y : J → ℝ),
      (x ⬝ᵥ ((M - act A B G) *ᵥ y))^2 ≤ ε^2 * quad A x * quad B y) :
    hs2 ((root ha.posSemidef)⁻¹ * (M - act A B G) * (Gᵀ * root ha.posSemidef)) ≤
      ε^2 * energy G A B := by
  let R := root ha.posSemidef
  let D := R⁻¹ * (M - act A B G)
  have ht (x : I → ℝ) (y : J → ℝ) :
      (x ⬝ᵥ (D *ᵥ y))^2 ≤ ε^2 * (x ⬝ᵥ x) * quad B y := by
    have hw := h (R⁻¹ *ᵥ x) y
    rw [← quad_compress,inv_root_congr ha,quad_one] at hw
    unfold D
    rw [← mulVec_mulVec,mv_dot,inv_symm (root_pd ha)]
    exact hw
  refine (hs_contraction hb ht (Gᵀ * R)).trans_eq ?_
  rw [energy_flip,ip,pd_symm ha,act,transpose_mul,transpose_transpose,root_symm]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm R]
  simp only [Matrix.mul_assoc]
  rw [root_mul,trace_mul_comm A]
  simp only [Matrix.mul_assoc]

lemma trace_product_lower (ha : A.PosDef) (hb : B.PosSemidef) (hg : energy G A B ≤ 1)
    (h : ∀ (x : I → ℝ) (y : J → ℝ),
      (x ⬝ᵥ ((M - act A B G) *ᵥ y))^2 ≤ ε^2 * quad A x * quad B y) :
    -(ε^2) ≤ ((M * Gᵀ) * (M * Gᵀ)).trace := by
  let R := root ha.posSemidef
  let N := R⁻¹ * M * (Gᵀ * R)
  let S := R * G * B * (R * G)ᵀ
  have hs : Sᵀ = S := symm_of_psd (tr_congr (R*G) hb)
  have hd : N - S = R⁻¹ * (M - act A B G) * (Gᵀ * R) := by
    unfold N S
    rw [Matrix.mul_sub,Matrix.sub_mul,act,symm_of_psd hb,transpose_mul,root_symm]
    simp only [← Matrix.mul_assoc]
    rw [inv_root_act ha]
  have ht : (N * N).trace = ((M * Gᵀ) * (M * Gᵀ)).trace := by
    unfold N
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R R⁻¹,right_inv (root_pd ha),Matrix.one_mul,trace_mul_comm R⁻¹]
    simp only [Matrix.mul_assoc]
    rw [right_inv (root_pd ha),Matrix.mul_one]
  rw [← ht]
  refine le_trans ?_ (trace_sq_lower N S hs)
  rw [hd,neg_le_neg_iff]
  exact (local_error ha hb h).trans (mul_le_of_le_one_right (sq_nonneg _) hg)

omit [DecidableEq I] in
lemma asMat_ip (x y : I × J → ℝ) : ip (asMat x) (asMat y) = x ⬝ᵥ y := by
  simp only [ip_sum,asMat,of_apply,dotProduct,Fintype.sum_prod_type]

omit [DecidableEq I] in
lemma asMat_energy (x : I × J → ℝ) (P : Mat I) (Q : Mat J) :
    energy (asMat x) P Q = quad (P ⊗ₖ Q) x := by
  rw [energy,act,← asMat_mul,asMat_ip,quad]

omit [DecidableEq I] in
lemma pair_realign (F : Matrix (I × K) (J × L) ℝ) (x : I × J → ℝ) (y : K × L → ℝ) :
    ip F (asMat x ⊗ₖ asMat y) = x ⬝ᵥ (realign F *ᵥ y) := by
  rw [← ip_realign,ip_sum]
  simp only [dotProduct,mulVec_apply,Matrix.row_apply,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change realign F i j * (x i * y j) = _
  ring

omit [DecidableEq I] in
/-- A cut estimate in coordinates indexed by sets of row and column slots.
The error only has to be small against a product of two test matrices. -/
theorem cut_trace_lower {P : Mat I} {Q : Mat J} {U : Mat K} {V : Mat L}
    (hp : P.PosDef) (hq : Q.PosDef) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (F H : Matrix (I × K) (J × L) ℝ)
    (hh : energy H (P ⊗ₖ U) (Q ⊗ₖ V) ≤ 1)
    (h : ∀ (w : Matrix I J ℝ) (v : Matrix K L ℝ),
      |ip (F - act (P ⊗ₖ U) (Q ⊗ₖ V) H) (w ⊗ₖ v)| ≤
        ε * √(energy w P Q) * √(energy v U V)) :
    -(ε^2) ≤ (realign F * (realign H)ᵀ * (realign F * (realign H)ᵀ)).trace := by
  have ha := kron_pd hp hq
  have hb := kron_psd hu hv
  rw [energy,← ip_realign,realign_act,← energy] at hh
  refine trace_product_lower ha hb hh ?_
  intro x y
  have ht := pow_le_pow_left₀ (abs_nonneg _) (h (asMat x) (asMat y)) 2
  rw [pair_realign,realign_sub,realign_act,asMat_energy,asMat_energy,sq_abs,
    mul_pow,mul_pow,sq_sqrt (quad_nonneg ha.posSemidef x),sq_sqrt (quad_nonneg hb y)] at ht
  exact ht

#print axioms cut_trace_lower

end LogRank.ScaleAlgebra
