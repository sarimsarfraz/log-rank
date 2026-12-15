module
public import LogRank.ScaleWeight.Pairing

/-! Comparing a common label to independent labels uses only one concentrated pair. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

lemma decorrelate (μ : Law X) (f g : X → ℝ) (ht : μ.E (fun x => |f x - μ.E f|) ≤ c)
    (hr : 0 ≤ R) (hg : ∀ x, 0 < μ x → |g x| ≤ R) :
    |μ.E (fun x => f x * g x) - μ.E (fun x => μ.E fun y => f x * g y)| ≤ c * R := by
  have he : μ.E (fun x => (f x - μ.E f) * g x) =
      μ.E (fun x => f x * g x) - μ.E (fun x => μ.E fun y => f x * g y) := by
    simp only [sub_mul,Law.E_sub,Law.E_mul_left,Law.E_mul_right]
  rw [← he]
  apply (μ.abs_E_le _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hr)
  rw [← Law.E_mul_right]
  refine μ.E_mono fun x hx => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hg x hx) (abs_nonneg _)

lemma compare_one (hk : 2 ≤ K) (hb : 0 < b) (hl : 192/b ≤ log K)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hw : Bdd μ w 1) (hz : Bdd μ z 1)
    (hm : ScaleTransfer.Mixed μ K b v w)
    {A : Matrix W V ℝ} {H : Matrix Z U ℝ} (hA : Op A R) (hH : Op H R) :
    |common μ (A ⊗ₖ H) v u w z - apart μ (A ⊗ₖ H) v u w z| ≤ R * (2*K^(-b/3)) * R := by
  have ht := mixed_abs hk hb le_rfl hl hv hw hm
    (shift_zero μ (by rw [sub_self,rpow_zero]; norm_num)) hA.transpose
  have he : test Aᵀ v w = fun x => w x ⬝ᵥ (A *ᵥ v x) := by
    funext x
    rw [test,mv_dot,transpose_transpose,dotProduct_comm]
  rw [he] at ht
  simp only [common,apart,kron_prodVec,prod_dot]
  exact decorrelate μ _ _ ht hH.nn (test_bound hH hz hu)

lemma compare_factors (hk : 2 ≤ K) (hb : 0 < b) (hl : 192/b ≤ log K)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hw : Bdd μ w 1) (hz : Bdd μ z 1)
    (hm : ScaleTransfer.Mixed μ K b v w)
    {d : Factors W Z V U} (hd : d.Cost R) :
    |common μ d.matrix v u w z - apart μ d.matrix v u w z| ≤ R^4 * (2*K^(-b/3)) := by
  have hr := show 0 < K by linarith
  rw [Factors.matrix,common_sum,apart_sum,← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i _ => compare_one hk hb hl hv hu hw hz hm (hd.2.1 i) (hd.2.2 i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hd.1 ?_).trans_eq (by ring)
  rw [mul_right_comm,← sq]
  positivity

end LogRank.ScaleWeight
