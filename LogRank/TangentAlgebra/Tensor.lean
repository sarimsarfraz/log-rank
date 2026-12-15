module

public import LogRank.TangentAlgebra.Spec
public import LogRank.ScaleModel.Operator
public import LogRank.ScaleAlgebra.Pair

/-!
# One-sided contractions and tensor trace norms
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {A : Matrix I J ℝ} {a : ℝ}

lemma op_fnorm_left (h : Op A a) (B : Matrix J K ℝ) :
    fnorm (A * B) ≤ a * fnorm B := by
  rw [fnorm_iff (mul_nonneg h.nn (fnorm_nn _)),mul_pow,fnorm_sq]
  exact h.hs_left _

lemma op_fnorm_right (h : Op A a) (B : Matrix K I ℝ) :
    fnorm (B * A) ≤ a * fnorm B := by
  rw [fnorm_iff (mul_nonneg h.nn (fnorm_nn _)),mul_pow,fnorm_sq]
  exact h.hs_right _

lemma op_normalize (h : Op A a) (ha : 0 < a) : Small (a⁻¹ • A) := by
  have ht := h.scale (inv_pos.mpr ha).le
  rw [inv_mul_cancel₀ ha.ne'] at ht
  exact ht.small

lemma op_nuclear_left (h : Op A a) (ha : 0 < a) (B : Matrix J K ℝ) :
    nuclear (A*B) ≤ a * nuclear B := by
  have h' := contract_left B (op_normalize h ha)
  rw [Matrix.smul_mul,ScaleNuclear.scale,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha] at h'
  exact h'

lemma op_nuclear_right (h : Op A a) (ha : 0 < a) (B : Matrix K I ℝ) :
    nuclear (B*A) ≤ a * nuclear B := by
  have h' := contract_right B (op_normalize h ha)
  rw [Matrix.mul_smul,ScaleNuclear.scale,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha] at h'
  exact h'

lemma op_dual (h : Op A a) (ha : 0 < a) (B : Matrix I J ℝ) :
    ip A B ≤ a * nuclear B := by
  have h' := (le_abs_self _).trans (ScaleNuclear.dual B (op_normalize h ha))
  rw [ip_comm,ip_scale,inv_mul_le_iff₀ ha] at h'
  exact h'

/-- Polar factorization of each input suffices for this tensor inequality. -/
lemma nuclear_kron (A : Matrix I J ℝ) (B : Matrix K L ℝ) :
    nuclear (A ⊗ₖ B) ≤ nuclear A * nuclear B := by
  let R := root (cogram_psd A)
  let S := root (cogram_psd B)
  obtain ⟨ha,hu⟩ := factor (show Dom (A*Aᵀ) (R*Rᵀ) by
    rw [show Rᵀ = R from root_symm _,show R*R = _ from root_mul (cogram_psd A)]
    exact Dom.refl _)
  obtain ⟨hb,hv⟩ := factor (show Dom (B*Bᵀ) (S*Sᵀ) by
    rw [show Sᵀ = S from root_symm _,show S*S = _ from root_mul (cogram_psd B)]
    exact Dom.refl _)
  have h := contract_right (R ⊗ₖ S) (small_kron hu hv)
  rwa [← mul_kronecker_mul,ha,hb,psd_eq (kron_psd (root_psd _) (root_psd _)),
    trace_kronecker] at h

/-- Splitting a dominating pair of Gram matrices costs one contraction per summand. -/
lemma split_factor {A : Matrix I L ℝ} {B : Matrix J L ℝ} {C : Matrix K L ℝ}
    (h : Dom (Aᵀ * A) (Bᵀ*B + Cᵀ*C)) :
    ∃ U : Matrix I J ℝ, ∃ V : Matrix I K ℝ, Small U ∧ Small V ∧ A = U*B + V*C := by
  let D : Matrix (J ⊕ K) L ℝ := Matrix.of (Sum.elim B C)
  have hd : Dᵀ * D = Bᵀ*B + Cᵀ*C := by
    ext i j
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.add_apply]
    rfl
  obtain ⟨he,ho⟩ := factor (show Dom (Aᵀ * Aᵀᵀ) (Dᵀ * Dᵀᵀ) by
    rwa [transpose_transpose,transpose_transpose,hd])
  let Q := (back Dᵀ * Aᵀ)ᵀ
  have hq : Small Q := ho.transpose
  let U := Q * push (Sum.inl : J → J ⊕ K)
  let V := Q * push (Sum.inr : K → J ⊕ K)
  refine ⟨U,V,hq.comp (push_small Sum.inl_injective),hq.comp (push_small Sum.inr_injective),?_⟩
  have ht : A = Q * D := by
    have ht := congrArg Matrix.transpose he.symm
    rw [transpose_mul,transpose_transpose,transpose_transpose] at ht
    exact ht
  rw [ht]
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.mul_apply,Matrix.mul_apply]
  simp only [U,V,mul_push_apply]
  rfl

lemma approximate_factor {A : Matrix I L ℝ} {B : Matrix J L ℝ} {C : Matrix K L ℝ}
    (ha : 0 ≤ a) (h : Dom (Aᵀ * A) ((a • B)ᵀ * (a • B) + Cᵀ*C)) :
    ∃ T : Matrix I J ℝ, Op T a ∧ fnorm (A - T*B) ≤ fnorm C := by
  obtain ⟨U,V,hu,hv,he⟩ := split_factor h
  refine ⟨a • U,by simpa using (Op.of_small hu).scale ha,?_⟩
  rw [he,Matrix.mul_smul,Matrix.smul_mul,add_sub_cancel_left]
  exact fnorm_small_left hv _

variable {V Y : Type} [Fintype V] [Fintype Y] [DecidableEq V] {μ : Law Y}
  {s : Y → V → ℝ} {M η : ℝ}

lemma thetaRoot_transpose (μ : Law Y) (s : Y → V → ℝ) :
    (thetaRoot μ s)ᵀ = thetaRoot μ s := root_symm _

lemma thetaRoot_gram (μ : Law Y) (s : Y → V → ℝ) :
    (thetaRoot μ s)ᵀ * thetaRoot μ s = second μ s := root_gram _

/-- Approximate the doubled sample without ever inverting the covariance. -/
theorem Relative.whiten (h : Relative μ s M η) :
    ∃ R : Matrix Y (V × V) ℝ, Op R (√M) ∧
      fnorm (doubleSample μ s - R * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η := by
  obtain ⟨Δ,hΔ,ht,hd⟩ := h.comparison
  obtain ⟨R,ho,he⟩ := approximate_factor (B := thetaRoot μ s ⊗ₖ thetaRoot μ s)
    (A := doubleSample μ s) (C := root hΔ) (sqrt_nonneg M) (by
      rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        mul_self_sqrt (zero_le_one.trans h.hM),kron_trans,← mul_kronecker_mul,
        thetaRoot_gram,root_gram]
      exact hd)
  refine ⟨R,ho,he.trans ?_⟩
  rwa [fnorm_iff h.hη,hs2_tr,root_gram]

end LogRank.TangentAlgebra

