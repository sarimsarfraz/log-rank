module
public import LogRank.ScaleNuclear.Dual
public import LogRank.CubeJets.Norm

/-! Trace-norm calculus for arbitrary real rectangular matrices. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNuclear
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I J L N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype N]

lemma ip_scale (r : ℝ) (A B : Matrix I J ℝ) :
    ip (r • A) B = r * ip A B := by
  rw [ip,ip,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]

@[simp] lemma scale (r : ℝ) (A : Matrix I J ℝ) :
    nuclear (r • A) = |r| * nuclear A := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T,ht,he⟩ := polar (r • A)
    rw [← he,ip_scale]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (dual A ht) (abs_nonneg _))
  · obtain ⟨T,ht,he⟩ := polar A
    have h := dual (r • A) ht
    rwa [ip_scale,he,abs_mul,abs_of_nonneg (nonneg A)] at h

@[simp] lemma zero : nuclear (0 : Matrix I J ℝ) = 0 := by
  simpa only [zero_smul,abs_zero,zero_mul] using scale 0 (0 : Matrix I J ℝ)

@[simp] lemma neg (A : Matrix I J ℝ) : nuclear (-A) = nuclear A := by
  simpa using scale (-1) A

lemma sub_le (A B : Matrix I J ℝ) : nuclear (A-B) ≤ nuclear A + nuclear B := by
  simpa only [sub_eq_add_neg,neg] using triangle A (-B)

lemma sub_comm (A B : Matrix I J ℝ) : nuclear (A-B) = nuclear (B-A) := by
  rw [← neg,neg_sub]

lemma variation (A B : Matrix I J ℝ) : |nuclear A - nuclear B| ≤ nuclear (A-B) := by
  have h := triangle (A-B) B
  have g := triangle (B-A) A
  rw [sub_add_cancel] at h g
  rw [sub_comm B] at g
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma trace_le (M : Mat I) : M.trace ≤ nuclear M :=
  (le_abs_self _).trans (trace_le_nuclear M)

theorem psd_eq {M : Mat I} (h : M.PosSemidef) : nuclear M = M.trace := by
  obtain ⟨T,ht,he⟩ := polar M
  refine le_antisymm ?_ (trace_le _)
  rw [← he,ip_flip]
  exact (le_abs_self _).trans (psd_contract h ht.transpose)

lemma gram_eq (A : Matrix I J ℝ) : nuclear (Aᵀ * A) = hs2 A := by
  rw [psd_eq (gram_psd _),← hs2_tr]

theorem schatten (A : Matrix I L ℝ) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) ≤ fnorm A * fnorm B := by
  obtain ⟨T,ht,he⟩ := polar (A*Bᵀ)
  rw [← he,right_adjoint,transpose_transpose]
  exact (le_abs_self _).trans ((ip_bound _ _).trans
    (mul_le_mul_of_nonneg_left (fnorm_small_left ht B) (fnorm_nn _)))

lemma schatten_sq (A : Matrix I L ℝ) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) ^ 2 ≤ hs2 A * hs2 B := by
  simpa only [mul_pow,fnorm_sq] using pow_le_pow_left₀ (nonneg _) (schatten A B) 2

lemma schatten' (A : Matrix I L ℝ) (B : Matrix L J ℝ) :
    nuclear (A * B) ≤ fnorm A * fnorm B := by
  simpa only [transpose_transpose,fnorm_tr] using schatten A Bᵀ

lemma product_le {A : Matrix I L ℝ} {C : Matrix N L ℝ}
    (h : Dom (Aᵀ * A) (Cᵀ * C)) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) ≤ nuclear (C * Bᵀ) := by
  obtain ⟨he,ht⟩ := factor (show Dom (Aᵀ * Aᵀᵀ) (Cᵀ * Cᵀᵀ) by
    simpa only [transpose_transpose] using h)
  have h' := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_transpose,transpose_transpose] at h'
  conv_lhs => rw [← h',Matrix.mul_assoc]
  exact contract_left _ ht.transpose

lemma product_eq {A : Matrix I L ℝ} {C : Matrix N L ℝ}
    (h : Aᵀ * A = Cᵀ * C) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) = nuclear (C * Bᵀ) :=
  (product_le (by rw [h]; exact Dom.refl _) B).antisymm
    (product_le (by rw [h]; exact Dom.refl _) B)

lemma flip (A : Matrix I L ℝ) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) = nuclear (B * Aᵀ) := by
  rw [← transpose_eq,transpose_mul,transpose_transpose]

theorem product_root (A : Matrix I L ℝ) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) = nuclear (root (gram_psd A) * root (gram_psd B)) := by
  rw [product_eq (root_gram (gram_psd A)).symm,flip,
    product_eq (root_gram (gram_psd B)).symm,flip,root_symm]

lemma fnorm_root {M : Mat I} (h : M.PosSemidef) :
    fnorm (root h) = √(M.trace) := by
  rw [fnorm,hs2_tr,root_gram]

lemma fnorm_root_gram (A : Matrix I J ℝ) : fnorm (root (gram_psd A)) = fnorm A := by
  rw [fnorm_root,← hs2_tr]
  rfl

end LogRank.ScaleNuclear
