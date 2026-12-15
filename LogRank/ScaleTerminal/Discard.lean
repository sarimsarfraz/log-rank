module
public import LogRank.ScaleTerminal.Maps

/-! A discarded summand is small for every fixed last vector on one support.
The product estimate handles an individual vector. The operator estimate
makes the exceptional set independent of that vector. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


open Stretched

variable {X I H Z : Type} [Fintype X] [Fintype I] [Fintype H] [Fintype Z]
  [DecidableEq I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {b : Pass} {ζ ε : ℝ} {k : ℕ}

omit [DecidableEq I] in
lemma discard_rank (t : I → Bin b.mid)
    (hd : (Fintype.card Z:ℝ) ≤ b.W*b.s.T^k)
    (ht : k < ∑ i, Bin.index (t i)) :
    (∏ i, (b.s.T^Bin.index (t i))⁻¹) * Fintype.card Z ≤ b.W/b.s.T := by
  rw [prod_inv_distrib,prod_pow_eq_pow_sum]
  have hT := Numeric.tpos b
  calc
    _ ≤ (b.s.T^(k+1))⁻¹*(b.W*b.s.T^k) :=
      mul_le_mul (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ b.s.ht (Nat.succ_le_of_lt ht)))
        hd (by positivity) (by positivity)
    _ = b.W/b.s.T := by rw [pow_succ]; field_simp

lemma discarded_mean (h : b.Tail ζ ε) (t : I → Bin b.mid)
    (hI : Fintype.card I ≤ b.p+1)
    (hd : (Fintype.card Z:ℝ) ≤ b.W*b.s.T^k)
    (ht : k < ∑ i, Bin.index (t i))
    (hU : (Fintype.card (∀ i, U i):ℝ) ≤ b.s.K^b.s.D)
    {u : X → ∀ i, U i → ℝ} (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hs : ∀ i, Scalar μ b.s.K b.rankRate (fun x => u x i))
    (hp : ∀ i, Spread μ (fun x => u x i) (b.s.T^Bin.index (t i))⁻¹)
    {A : Matrix Z ((∀ i, U i) × H) ℝ} (ha : Op A b.raw)
    {v : H → ℝ} (hv : vnorm v ≤ 1) :
    μ.E (fun x => vnorm (A *ᵥ prodVec (product (u x)) v)^2) ≤
      (2*b.scale^(2*(b.p+1))*(b.W/b.s.T)+2*ε^2)*b.raw^2 := by
  have hT := Numeric.tpos b
  have hl := Numeric.scale h
  have hh := product_image (μ := μ) (u := u) b.s.multi b.s.hk b.s.hd h.rate h.rate'
    h.hε h.hε' (Numeric.multi_size h hI) hU hu hs (fun i => by positivity) hp (lastMap_op ha hv)
  simp only [lastMap_apply] at hh
  refine hh.trans ?_
  rw [mul_assoc (2*_)]
  have hc := discard_rank t hd ht
  have hs' := pow_le_pow_right₀ hl (Nat.mul_le_mul_left 2 hI)
  have hp' : 0 ≤ (∏ i, (b.s.T^Bin.index (t i))⁻¹) * Fintype.card Z :=
    mul_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (add_le_add_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hs' (by norm_num)) hc hp' (by positivity)) _)
      (sq_nonneg _)

lemma discard_prob (h : b.Tail ζ ε) (t : I → Bin b.mid)
    (hI : Fintype.card I ≤ b.p+1)
    (hd : (Fintype.card Z:ℝ) ≤ b.W*b.s.T^k)
    (ht : k < ∑ i, Bin.index (t i))
    (hU : (Fintype.card (∀ i, U i):ℝ) ≤ b.s.K^b.s.D)
    (hH : (Fintype.card H:ℝ) ≤ b.s.K^b.s.D)
    (hZ : (Fintype.card Z:ℝ) ≤ b.s.K^b.s.D)
    {u : X → ∀ i, U i → ℝ} (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hs : ∀ i, Scalar μ b.s.K b.rankRate (fun x => u x i))
    (hp : ∀ i, Spread μ (fun x => u x i) (b.s.T^Bin.index (t i))⁻¹)
    (hs' : Scalar μ b.s.K b.rankRate (fun x => product (u x)))
    {A : Matrix Z ((∀ i, U i) × H) ℝ} (ha : Op A b.raw) :
    μ.prob (fun x => ∃ v : H → ℝ, vnorm v ≤ 1 ∧
      ζ < vnorm (A *ᵥ prodVec (product (u x)) v)) ≤ exp (-(b.s.K^(b.rankRate/2))) := by
  have hr := Numeric.raw b
  have hop := b.s.operator b.s.hk b.s.hd (show 4 ≤ 4*b.raw by linarith only [hr])
    h.rate h.rate' h.hε h.hε' h.operator hU hH hZ μ _ A
    (ha.mono (by linarith only [hr])).bound (fun x hx => product_unit (hu x hx)) hs'
  refine le_trans (prob_mono_on μ ?_) hop
  rintro x _ ⟨v,hv,hx⟩
  have hh := discarded_mean h t hI hd ht hU hu hs hp ha hv
  have hv' : v ⬝ᵥ v ≤ 1 := by simpa using (vnorm_iff zero_le_one).mp hv
  refine ⟨v, lt_of_le_of_lt (le_trans ?_ h.trim) (pow_lt_pow_left₀ hx h.hζ.le (by decide))⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add hh (mul_le_of_le_one_right (sq_nonneg _) hv')) (sq_nonneg _)

end LogRank.ScaleTerminal
