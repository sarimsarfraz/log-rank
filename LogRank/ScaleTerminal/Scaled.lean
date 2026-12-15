module
public import LogRank.ScaleTerminal.Small

/-! Mixed moment errors on a common support for words with uniformly bounded factors. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  [DecidableEq I] [DecidableEq J] {U : I → Type} {V : J → Type}
  [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]
  {μ : Law X} {B δ : ℝ}

omit [DecidableEq I] [∀ i, Fintype (U i)] in
lemma scale_product (r : ℝ) (u : ∀ i, U i → ℝ) :
    product (fun i => r • u i) = r^Fintype.card I • product u := by
  funext y
  simp only [product,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ]

lemma scale_test (μ : Law X) (A : Matrix (∀ j, V j) (∀ i, U i) ℝ)
    (r : ℝ) (u : ∀ i, X → U i → ℝ) (v : ∀ j, X → V j → ℝ) :
    actualTest μ A (fun i x => r • u i x) (fun j x => r • v j x) =
      r^(Fintype.card I + Fintype.card J) * actualTest μ A u v := by
  simp only [actualTest,scale_product,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,Law.E_mul_left,pow_add]
  ring

lemma unit_normalize {V : Type} [Fintype V] {u : X → V → ℝ}
    (hB : 1 ≤ B) (hu : Bdd μ u B) :
    Bdd μ (fun x => B⁻¹ • u x) 1 := by
  have hb := zero_lt_one.trans_le hB
  intro x hx
  rw [vnorm_scale,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb,mul_one]
  exact hu x hx

lemma error_normalize {V : Type} [Fintype V] {u v : X → V → ℝ}
    (hB : 1 ≤ B) (hu : Bdd μ (u-v) δ) :
    μ.E (fun x => vnorm (B⁻¹ • u x - B⁻¹ • v x)) ≤ δ := by
  have hb := zero_lt_one.trans_le hB
  apply μ.E_le_of_forall_le
  intro x hx
  rw [← smul_sub,vnorm_scale,abs_of_pos (inv_pos.mpr hb)]
  exact (mul_le_of_le_one_left (vnorm_nn _) (inv_le_one_of_one_le₀ hB)).trans (hu x hx)

lemma scaled_change {A : Matrix (∀ j, V j) (∀ i, U i) ℝ} (hA : Small A)
    {u u' : ∀ i, X → U i → ℝ} {v v' : ∀ j, X → V j → ℝ}
    {m : ℕ} (hm : Fintype.card I + Fintype.card J ≤ m) (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hu : ∀ i, Bdd μ (u i) B) (hu' : ∀ i, Bdd μ (u' i) B)
    (hv : ∀ j, Bdd μ (v j) B) (hv' : ∀ j, Bdd μ (v' j) B)
    (he : ∀ i, Bdd μ (u i-u' i) δ) (he' : ∀ j, Bdd μ (v j-v' j) δ) :
    |actualTest μ A u v - actualTest μ A u' v'| ≤ wordLoss m B*δ := by
  have hb := zero_lt_one.trans_le hB
  have ht := actual_change μ hA (fun i => unit_normalize hB (hu i))
    (fun i => unit_normalize hB (hu' i)) (fun j => unit_normalize hB (hv j))
    (fun j => unit_normalize hB (hv' j)) (fun i => error_normalize hB (he i))
    (fun j => error_normalize hB (he' j))
  rw [scale_test,scale_test, ← mul_sub,abs_mul,abs_of_pos (by positivity),inv_pow,
    inv_mul_le_iff₀ (by positivity),← mul_assoc,mul_comm _ (_ + _)] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (loss_base m hB)) hd)
  exact mul_le_mul (by exact_mod_cast hm) (pow_le_pow_right₀ hB hm) (by positivity)
    (by positivity)

end LogRank.ScaleTerminal
