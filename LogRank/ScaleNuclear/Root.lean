module
public import LogRank.ScaleNuclear.Basic

/-! Powers–Størmer inequality by the spectral sign test and perturbations of pairings. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNuclear
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I J L N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype N]

/-- A maximizing sign on nonzero eigenspaces, completed by +1 on the kernel. -/
def sgn (a : ℝ) := if a < 0 then (-1:ℝ) else 1

lemma sgn_mul (a : ℝ) : sgn a * a = |a| := by
  unfold sgn
  split
  · rw [neg_one_mul,abs_of_neg ‹_›]
  · rw [one_mul,abs_of_nonneg (le_of_not_gt ‹_›)]

lemma sgn_small [DecidableEq I] (e : Frame I) (f : I → ℝ) :
    Small (e.op fun i => sgn (f i)) := by
  have he : (fun i => sgn (f i) * sgn (f i)) = fun _ => (1:ℝ) := by
    ext i
    unfold sgn
    split <;> norm_num
  intro v
  rw [← quad_gram,e.op_symm,e.op_mul,he,e.op_one,quad,one_mulVec]

lemma ps_test {U V : Mat I} (hu : U.PosSemidef) (hv : V.PosSemidef) :
    hs2 (U - V) ≤ nuclear (U * U - V * V) := by
  have hd : (U-V).IsHermitian := hu.isHermitian.sub hv.isHermitian
  let e := frame hd
  let f := hd.eigenvalues
  have he : e.op f = U-V := spectral hd
  let T := e.op fun i => sgn (f i)
  let R := e.op fun i => |f i|
  have h₁ : T * (U-V) = R := by
    rw [← he]
    simp only [T,e.op_mul,sgn_mul,R]
  have h₂ : (U-V) * T = R := by
    rw [← he]
    unfold T R
    rw [e.op_mul]
    exact congrArg _ (funext fun i => (mul_comm _ _).trans (sgn_mul _))
  have hcross : ip (U*U-V*V) T = ((U+V) * R).trace := by
    have h : U*U-V*V = (U-V) * U + V * (U-V) := by
      rw [Matrix.sub_mul,Matrix.mul_sub]
      abel
    rw [ip_flip,show Tᵀ = T from e.op_symm _,h,Matrix.add_mul,trace_add,
      trace_mul_cycle,h₁,trace_mul_comm R,Matrix.mul_assoc,h₂,← trace_add,← Matrix.add_mul]
  refine le_trans ?_ ((le_abs_self _).trans (dual _ (sgn_small e f)))
  rw [hcross,hs2_tr,← he,e.op_symm,e.op_mul,e.op_trace,e.trace_op]
  refine sum_le_sum fun i _ => ?_
  have h : |f i| ≤ quad (U+V) (e.U.col i) := by
    rw [← e.op_basis f i,he,quad_sub,quad_plus]
    have := quad_nonneg hu (e.U.col i)
    have := quad_nonneg hv (e.U.col i)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← abs_mul_abs_self (f i)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- No strict positivity, invertibility or common support assumption. -/
theorem powers_stormer {A B : Mat I} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    hs2 (root ha - root hb) ≤ nuclear (A - B) := by
  simpa only [root_mul] using ps_test (root_psd ha) (root_psd hb)

lemma diff_mul (A C : Matrix I L ℝ) (B D : Matrix L J ℝ) :
    |nuclear (A * B) - nuclear (C * D)| ≤
      fnorm (A-C) * fnorm B + fnorm C * fnorm (B-D) := by
  apply (variation _ _).trans
  rw [show A * B - C * D = (A-C) * B + C * (B-D) by
    rw [Matrix.sub_mul,Matrix.mul_sub]; abel]
  exact (triangle _ _).trans (add_le_add (schatten' _ _) (schatten' _ _))

variable {P : Type} [Fintype P]

/-- Both row spaces may change. The estimates concern only the column Grams. -/
theorem pairing {A : Matrix I L ℝ} {B : Matrix J L ℝ}
    {C : Matrix N L ℝ} {D : Matrix P L ℝ} {γ : ℝ}
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (ha : hs2 A ≤ 1) (hb : hs2 B ≤ 1)
    (hc : nuclear (Aᵀ * A - Cᵀ * C) ≤ γ^2)
    (hd : nuclear (Bᵀ * B - Dᵀ * D) ≤ γ^2) :
    |nuclear (A * Bᵀ) - nuclear (C * Dᵀ)| ≤ 3 * γ := by
  have h₁ := (fnorm_iff hg).mpr ((powers_stormer (gram_psd A) (gram_psd C)).trans hc)
  have h₂ := (fnorm_iff hg).mpr ((powers_stormer (gram_psd B) (gram_psd D)).trans hd)
  have h₃ : fnorm (root (gram_psd B)) ≤ 1 := by
    rw [fnorm_root_gram,fnorm_iff zero_le_one,one_pow]
    exact hb
  have h₄ : fnorm (root (gram_psd C)) ≤ 2 := by
    have h := fnorm_sub (root (gram_psd A)) (root (gram_psd A) - root (gram_psd C))
    rw [sub_sub_cancel,fnorm_root_gram C,fnorm_root_gram A] at h
    rw [fnorm_root_gram]
    have t : fnorm A ≤ 1 := by rwa [fnorm_iff zero_le_one,one_pow]
    linarith
  rw [product_root,product_root C D]
  refine (diff_mul _ _ _ _).trans ?_
  calc
    _ ≤ γ * 1 + 2 * γ :=
      add_le_add (mul_le_mul h₁ h₃ (fnorm_nn _) hg)
        (mul_le_mul h₄ h₂ (fnorm_nn _) (by norm_num))
    _ = _ := by ring

end LogRank.ScaleNuclear
