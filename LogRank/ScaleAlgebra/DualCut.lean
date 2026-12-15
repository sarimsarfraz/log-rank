module

public import LogRank.ScaleAlgebra.Sandwich

/-!
# Dual tensor estimates with auxiliary positions
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {I J K L U V : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype U] [Fintype V]

lemma ip_cogram (Z : Matrix I U ℝ) (X : Mat I) :
    ip (Z * Zᵀ) X = ip Z (X * Z) := by
  rw [ip,ip,transpose_mul,transpose_transpose,Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc]

lemma probe_cogram (Z : Matrix (I × J) U ℝ) (P : Matrix K I ℝ) (Q : Matrix L J ℝ) :
    hs2 ((P ⊗ₖ Q) * Z) = probe (Z * Zᵀ) (Pᵀ * P) (Qᵀ * Q) := by
  rw [probe,mul_kronecker_mul,← kron_trans,ip_cogram,← ip_self,ip_adjoint,
    Matrix.mul_assoc]

omit [Fintype K] in
lemma tr_congr (P : Matrix K I ℝ) {S : Mat I} (hs : S.PosSemidef) :
    (P * S * Pᵀ).PosSemidef := by
  simpa only [transpose_transpose] using psd_compress hs Pᵀ

lemma gram_tr {S : Mat I} (hs : S.PosSemidef) :
    fnorm (root hs)^2 = S.trace := by rw [fnorm_sq,hs2_tr,root_gram]

lemma real_square_of_square_le {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y :=
  (abs_le_of_sq_le_sq' h hy).2

variable {S : Mat I} {T : Mat J} {c : ℝ}
variable [DecidableEq K] [DecidableEq L]

lemma inv_cost {C X : Mat K} (hc : C.PosSemidef) (hx : X.PosDef)
    (hd : Dom C (X * X)) : cost X⁻¹ C ≤ C.trace := by
  have h := hd.compress X⁻¹
  rw [inv_symm hx,← Matrix.mul_assoc X⁻¹ X,left_inv hx,Matrix.one_mul,right_inv hx] at h
  rw [cost]
  exact (h.pair hc).trans_eq (by rw [Matrix.one_mul])

lemma inv_pair (Z : Matrix (K × L) U ℝ) (w : Matrix (I × J) U ℝ)
    (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    {X : Mat K} {Y : Mat L} (hx : X.PosDef) (hy : Y.PosDef) :
    ip ((X ⊗ₖ Y) * Z) (((X⁻¹ * P) ⊗ₖ (Y⁻¹ * Q)) * w) = ip Z ((P ⊗ₖ Q) * w) := by
  rw [ip_adjoint,kron_trans,pd_symm hx,pd_symm hy,← Matrix.mul_assoc,
    ← mul_kronecker_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,right_inv hx,right_inv hy,
    Matrix.one_mul,Matrix.one_mul]

omit [Fintype I] in
lemma inv_gram {X : Mat K} (hx : X.PosDef) (P : Matrix K I ℝ) :
    ((root hx.posSemidef)⁻¹ * P)ᵀ * ((root hx.posSemidef)⁻¹ * P) = Pᵀ * X⁻¹ * P := by
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Pᵀ,inv_root_gram hx]

/-- The regularized estimate. `U` indexes all auxiliary tensor positions, on
which both of the present weights act by the identity. -/
lemma dual_cut_pd (Z : Matrix (K × L) U ℝ) (w : Matrix (I × J) U ℝ)
    (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (hs : S.PosSemidef) (ht : T.PosSemidef)
    (ha : Dom (ptr (turn (w * wᵀ))) (S * S)) (hb : Dom (ptr (w * wᵀ)) (T * T))
    (hz : ∀ X : Mat K, X.PosSemidef → ∀ Y : Mat L, Y.PosSemidef →
      probe (Z * Zᵀ) X Y ≤ c * fnorm X * fnorm Y)
    {X : Mat K} {Y : Mat L} (hx : X.PosDef) (hy : Y.PosDef)
    (hp : Dom (P * S * Pᵀ) (X * X)) (hq : Dom (Q * T * Qᵀ) (Y * Y)) :
    (ip Z ((P ⊗ₖ Q) * w)^2)^2 ≤
      (c * fnorm X * fnorm Y)^2 * ((P * S * Pᵀ).trace * (Q * T * Qᵀ).trace) := by
  let A := root hx.posSemidef
  let B := root hy.posSemidef
  let z := (A ⊗ₖ B) * Z
  let v := ((A⁻¹ * P) ⊗ₖ (B⁻¹ * Q)) * w
  have hz' : hs2 z ≤ c * fnorm X * fnorm Y := by
    unfold z A B
    rw [probe_cogram,root_gram,root_gram]
    exact hz _ hx.posSemidef _ hy.posSemidef
  have hv : (hs2 v)^2 ≤ (P * S * Pᵀ).trace * (Q * T * Qᵀ).trace := by
    unfold v A B
    rw [probe_cogram,inv_gram hx,inv_gram hy]
    have hp' := psd_compress hx.inv.posSemidef P
    have hq' := psd_compress hy.inv.posSemidef Q
    refine (sandwich (cogram_psd w) hs ht ha hb hp' hq').trans ?_
    have hn := cost_nonneg ht hq'
    rw [cost_transport] at hn
    rw [cost_transport,cost_transport T]
    exact mul_le_mul (inv_cost (tr_congr P hs) hx hp) (inv_cost (tr_congr Q ht) hy hq)
      hn (tr_congr P hs).trace_nonneg
  have he : ip z v = ip Z ((P ⊗ₖ Q) * w) := inv_pair Z w P Q (root_pd hx) (root_pd hy)
  rw [← he]
  refine (pow_le_pow_left₀ (sq_nonneg _) (hs2_cs z v) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (hs2_nn _) hz' 2) hv (sq_nonneg _) (sq_nonneg _)

omit [DecidableEq K] [DecidableEq L] in
/-- Moving the test onto a vector costs just the traces of the two induced
densities. This limit argument never has to invert a singular matrix. -/
theorem dual_cut (Z : Matrix (K × L) U ℝ) (w : Matrix (I × J) U ℝ)
    (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (hc : 0 ≤ c) (hs : S.PosSemidef) (ht : T.PosSemidef)
    (ha : Dom (ptr (turn (w * wᵀ))) (S * S)) (hb : Dom (ptr (w * wᵀ)) (T * T))
    (hz : ∀ X : Mat K, X.PosSemidef → ∀ Y : Mat L, Y.PosSemidef →
      probe (Z * Zᵀ) X Y ≤ c * fnorm X * fnorm Y) :
    ip Z ((P ⊗ₖ Q) * w)^2 ≤ c * (P * S * Pᵀ).trace * (Q * T * Qᵀ).trace := by
  let C := P * S * Pᵀ
  let D := Q * T * Qᵀ
  have hp : C.PosSemidef := tr_congr P hs
  have hq : D.PosSemidef := tr_congr Q ht
  let X (t : ℝ) := t • (1 : Mat K) + root hp
  let Y (t : ℝ) := t • (1 : Mat L) + root hq
  let f (t : ℝ) := (c * fnorm (X t) * fnorm (Y t))^2 * (C.trace * D.trace)
  have h (t : ℝ) (ht' : 0 < t) : (ip Z ((P ⊗ₖ Q) * w)^2)^2 ≤ f t := by
    have hx : (X t).PosDef := (PosDef.one.smul ht').add_posSemidef (root_psd hp)
    have hy : (Y t).PosDef := (PosDef.one.smul ht').add_posSemidef (root_psd hq)
    have hl := square_reg (root_psd hp) ht'.le
    have hk := square_reg (root_psd hq) ht'.le
    rw [root_mul] at hl hk
    exact dual_cut_pd Z w P Q hs ht ha hb hz hx hy hl hk
  have hf : Continuous f := by
    unfold f X Y fnorm
    simp only [hs2_trace]
    fun_prop
  have ht0 := close_zero _ hf h
  apply real_square_of_square_le (mul_nonneg (mul_nonneg hc hp.trace_nonneg) hq.trace_nonneg)
  refine ht0.trans_eq ?_
  simp only [f,X,Y,zero_smul,zero_add,mul_pow,gram_tr]
  ring

#print axioms dual_cut

end LogRank.ScaleAlgebra
