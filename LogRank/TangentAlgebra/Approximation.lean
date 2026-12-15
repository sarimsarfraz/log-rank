module

public import LogRank.TangentAlgebra.Estimate

/-!
# Approximating the weighted factors without any inverse covariance
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel

variable {I V : Type} [Fintype I] [Fintype V] {U K z η Q : ℝ}
  {G X B : Matrix I V ℝ} {P R : Mat I} {θ : Mat V}

lemma mixed_dom (A B : Matrix I V ℝ) :
    Dom (Aᵀ * B) (Bᵀ * B + Aᵀ * A) := by
  intro v
  have h := dot_nn (A *ᵥ v - B *ᵥ v)
  rw [dot_sub_sq] at h
  rw [quad_plus,quad_gram,quad_gram,quad,← mulVec_mulVec,mv_dot,transpose_transpose]
  linarith only [h,dot_nn (A *ᵥ v),dot_nn (B *ᵥ v)]

/-- A quadratic completion followed by contraction factorization. The
operator bound on G is sufficient, even for a singular covariance. -/
theorem approximate_weight (hg : Op G U) (hk : 0 < K) (hz : 0 < z)
    (he : X * θ = z • (R * G)) (hd : Dom (Bᵀ*B) (Gᵀ * R * G)) :
    ∃ T : Matrix I V ℝ, Op T (K/z) ∧ fnorm (B - T*θ) ≤ U * fnorm X / K := by
  let A := K⁻¹ • (Xᵀ * G)
  have hu : Aᵀ * ((K/z) • θ) = Gᵀ * R * G := by
    rw [show A = _ from rfl,transpose_smul,transpose_mul,transpose_transpose,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,he,Matrix.mul_smul,
      smul_smul,smul_smul,show K⁻¹ * (K / z) * z = 1 by field_simp,one_smul,
      Matrix.mul_assoc]
  have hv := mixed_dom A ((K/z) • θ)
  rw [hu] at hv
  obtain ⟨T,ht,ht'⟩ := approximate_factor (by positivity : 0 ≤ K/z) (hd.trans hv)
  refine ⟨T,ht,ht'.trans ?_⟩
  rw [show A = _ from rfl,fnorm_scale,abs_of_pos (inv_pos.mpr hk),inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((op_fnorm_right hg Xᵀ).trans_eq
    (by rw [fnorm_tr])) hk.le

lemma weighted_copy [DecidableEq I] (hp : P.PosSemidef) (hd : Dom P R)
    (hn : ip (G*Gᵀ) R = 1) :
    fnorm (root hp * G) ≤ 1 ∧ Dom ((root hp * G)ᵀ * (root hp * G)) (Gᵀ*R*G) := by
  constructor
  · apply real_square_of_square_le zero_le_one
    rw [root_cost,ip_comm,one_pow]
    exact (ip_dom (cogram_psd G) hd).trans_eq hn
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (root hp)ᵀ,root_gram,← Matrix.mul_assoc]
  exact hd.compress G

lemma approximate_weight_size (hq : 1 ≤ Q) (hx : 0 < fnorm X)
    (hg : Op G (Q ^ 20)) (hz : 0 < z) (he : X * θ = z • (R * G))
    (hd : Dom (Bᵀ*B) (Gᵀ * R * G)) (hη : fnorm X^2 * η ≤ z^2 / Q^100) :
    ∃ (T : Matrix I V ℝ) (b : ℝ), Op T b ∧
      fnorm (B - T*θ) ≤ 1 / Q^10 ∧ b^2 * η ≤ 1 / Q^10 := by
  have h₀ : 0 < Q := zero_lt_one.trans_le hq
  obtain ⟨T,ht,ht'⟩ := approximate_weight hg (show 0 < Q^30 * fnorm X by positivity)
    hz he hd
  refine ⟨T,_,ht,ht'.trans_eq ?_,?_⟩
  · field_simp
  calc
    _ = Q^60 / z^2 * (fnorm X^2 * η) := by ring
    _ ≤ Q^60 / z^2 * (z^2 / Q^100) := mul_le_mul_of_nonneg_left hη (by positivity)
    _ = 1 / Q^40 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq (by norm_num))

variable {Y : Type} [Fintype Y] {M b : ℝ}
  {T : Matrix I V ℝ} {S L : Matrix Y (V × V) ℝ}

lemma pair_difference (B C : Matrix I V ℝ) :
    fnorm (B ⊗ₖ B - C ⊗ₖ C) ≤ fnorm (B-C) * (fnorm B + fnorm C) := by
  have he : B ⊗ₖ B - C ⊗ₖ C = (B-C) ⊗ₖ B + C ⊗ₖ (B-C) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,kron_entry]
    ring
  rw [he]
  exact (fnorm_add _ _).trans_eq (by rw [fnorm_kron,fnorm_kron]; ring)

lemma norm_change (A B : Matrix I V ℝ) : fnorm B ≤ fnorm A + fnorm (A-B) := by
  simpa only [sub_sub_cancel] using fnorm_sub A (A-B)

omit [Fintype I] [Fintype Y] in
lemma paired_root (T : Matrix I V ℝ) (L : Matrix Y (V × V) ℝ)
    (hθ : θᵀ = θ) :
    liftPair (T * θ) L = liftPair T (L * (θ ⊗ₖ θ)) := by
  rw [liftPair,liftPair,mul_kronecker_mul,Matrix.mul_assoc,transpose_mul,kron_trans,hθ]

lemma paired_approximation (ht : Op T b) (hl : Op L (√M))
    (hθ : θᵀ = θ) (hs : fnorm (S - L * (θ ⊗ₖ θ)) ≤ η) :
    fnorm (liftPair B L - liftPair T S) ≤
      √M * (fnorm (B - T*θ) * (fnorm B + fnorm (T*θ))) + b^2 * η := by
  have he : liftPair B L - liftPair T S =
      (liftPair B L - liftPair (T*θ) L) - (liftPair T S - liftPair (T*θ) L) := by abel
  rw [he]
  refine (fnorm_sub _ _).trans (add_le_add ?_ ?_)
  · rw [liftPair,liftPair,← Matrix.sub_mul]
    exact (op_fnorm_right hl.transpose _).trans
      (mul_le_mul_of_nonneg_left (pair_difference _ _) hl.nn)
  rw [paired_root T L hθ,liftPair,liftPair,← Matrix.mul_sub,← transpose_sub,sq]
  exact (op_fnorm_left (ht.kron ht) _).trans (mul_le_mul_of_nonneg_left
    (by rwa [fnorm_tr]) (mul_self_nonneg b))

end LogRank.TangentAlgebra

