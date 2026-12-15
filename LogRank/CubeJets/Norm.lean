module

public import LogRank.CubeJets.Kron

/-!
# Frobenius and Euclidean inequalities for finite real arrays
-/

@[expose] public section
noncomputable section
namespace LogRank.CubeJets
open SongZhang SongZhang.Gram PowersEntropy Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {V W E F I J : Type}

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

def fnorm (A : Matrix V E ℝ) : ℝ := √(hs2 A)
def vnorm (x : V → ℝ) : ℝ := √(x ⬝ᵥ x)

lemma fnorm_nn (A : Matrix V E ℝ) : 0 ≤ fnorm A := sqrt_nonneg _
lemma vnorm_nn (x : V → ℝ) : 0 ≤ vnorm x := sqrt_nonneg _

lemma fnorm_sq (A : Matrix V E ℝ) : fnorm A ^ 2 = hs2 A := sq_sqrt (hs2_nn _)
lemma vnorm_sq (x : V → ℝ) : vnorm x ^ 2 = x ⬝ᵥ x := sq_sqrt (dot_nn _)

lemma fnorm_iff {A : Matrix V E ℝ} {r : ℝ} (hr : 0 ≤ r) :
    fnorm A ≤ r ↔ hs2 A ≤ r^2 := by rw [fnorm,sqrt_le_iff,and_iff_right hr]

lemma vnorm_iff {x : V → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    vnorm x ≤ r ↔ x ⬝ᵥ x ≤ r^2 := by rw [vnorm,sqrt_le_iff,and_iff_right hr]

lemma fnorm_mono {A : Matrix V E ℝ} {B : Matrix W F ℝ} (h : hs2 A ≤ hs2 B) :
    fnorm A ≤ fnorm B := sqrt_le_sqrt h

lemma fnorm_scale (a : ℝ) (A : Matrix V E ℝ) :
    fnorm (a • A) = |a| * fnorm A := by
  rw [fnorm,hs2_scale,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  rfl

lemma vnorm_scale (a : ℝ) (x : V → ℝ) :
    vnorm (a • x) = |a| * vnorm x := by
  rw [vnorm,dot_scale,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  rfl

lemma fnorm_tr (A : Matrix V E ℝ) : fnorm Aᵀ = fnorm A := by
  rw [fnorm,hs2_transpose]
  rfl

lemma fnorm_kron (A : Matrix V E ℝ) (B : Matrix W F ℝ) :
    fnorm (A ⊗ₖ B) = fnorm A * fnorm B := by
  rw [fnorm,kron_cost,sqrt_mul (hs2_nn _)]
  rfl

lemma fnorm_inject (x : V → ℝ) (H : Matrix W E ℝ) :
    fnorm (inject x H) = vnorm x * fnorm H := by
  rw [fnorm,inject_cost,sqrt_mul (dot_nn _)]
  rfl

lemma vnorm_prod (x : V → ℝ) (y : W → ℝ) :
    vnorm (prodVec x y) = vnorm x * vnorm y := by
  rw [vnorm,prod_dot,sqrt_mul (dot_nn _)]
  rfl

lemma ip_bound (A B : Matrix V E ℝ) : |ip A B| ≤ fnorm A * fnorm B := by
  have h := sqrt_le_sqrt (hs2_cs A B)
  rwa [sqrt_sq_eq_abs,sqrt_mul (hs2_nn _)] at h

lemma dot_bound (x y : V → ℝ) : |x ⬝ᵥ y| ≤ vnorm x * vnorm y := by
  have h := sqrt_le_sqrt (dot_cs x y)
  rwa [sqrt_sq_eq_abs,sqrt_mul (dot_nn _)] at h

lemma fnorm_add (A B : Matrix V E ℝ) :
    fnorm (A+B) ≤ fnorm A + fnorm B := by
  rw [fnorm_iff (add_nonneg (fnorm_nn _) (fnorm_nn _)),← ip_self,ip_add,
    ip_comm A,ip_comm B,ip_add,ip_add,ip_self,ip_self,ip_comm B A,
    add_sq,fnorm_sq,fnorm_sq]
  linarith only [(le_abs_self _).trans (ip_bound A B)]

lemma fnorm_neg (A : Matrix V E ℝ) : fnorm (-A) = fnorm A := by
  simpa using fnorm_scale (-1) A

lemma fnorm_sub (A B : Matrix V E ℝ) :
    fnorm (A-B) ≤ fnorm A + fnorm B := by
  simpa [sub_eq_add_neg,fnorm_neg] using fnorm_add A (-B)

lemma fnorm_small_left {A : Matrix V E ℝ} (h : Small A) (B : Matrix E F ℝ) :
    fnorm (A*B) ≤ fnorm B := fnorm_mono (h.hs_left _)

lemma fnorm_small_right {A : Matrix V E ℝ} (h : Small A) (B : Matrix F V ℝ) :
    fnorm (B*A) ≤ fnorm B := fnorm_mono (h.hs_right _)

lemma fnorm_sym (A : Matrix (Two V) I ℝ) [Fintype I] :
    fnorm (sym A) ≤ fnorm A := fnorm_mono (sym_cost _)

end LogRank.CubeJets
