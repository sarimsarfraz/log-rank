module
public import LogRank.Solvable.Bias.Frame
public import LogRank.GroupFourier.Coset

/-!
# Endpoint bounds for one Fourier block

Center the sign by a signed upper bound on the absolute conditional
means. The average absolute distance to that endpoint is exactly the
increase in absolute bias. This controls the orbit sums and hence the
block by the averaged Gram identity.
-/

@[expose] public section
noncomputable section
namespace LogRank.Solvable
open GroupEntropy GroupEntropy.Table Nilpotent GroupBranch Bounded Finset
open scoped InnerProductSpace ComplexConjugate Matrix Classical

variable {G A ι : Type} [Group G] [Fintype G] [Fintype A] [Fintype ι]
  (f : G → Bool) (H : Subgroup G)

omit [Fintype ι] in
lemma conditional_vector (W : G → EuclideanSpace ℂ ι)
    (hw : ∀ g, ∀ x : H, W (g * x) = W g) :
    ∑ g, (mean (GroupBranch.slice f H g) : ℂ) • W g =
      ∑ g, (sign (f g) : ℂ) • W g := by
  ext i
  change EuclideanSpace.projₗ i (∑ g, (mean (GroupBranch.slice f H g) : ℂ) • W g) =
    EuclideanSpace.projₗ i (∑ g, (sign (f g) : ℂ) • W g)
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact conditional_sum f H (fun g => (W g i).re) fun g x => by rw [hw]
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  exact conditional_sum f H (fun g => (W g i).im) fun g x => by rw [hw]

def centered (M : ℝ) (g : G) := sign (f g) - sign (side f) * M

lemma conditional_norm (W : G → EuclideanSpace ℂ ι)
    (hw : ∀ g, ∀ x : H, W (g * x) = W g) (hu : ∀ g, ‖W g‖ = 1)
    {M : ℝ} (hm : ∀ g, |mean (GroupBranch.slice f H g)| ≤ M) :
    ‖∑ g, (centered f M g : ℂ) • W g‖ ≤ (M - |mean f|) * Fintype.card G := by
  have he : (∑ g, (centered f M g : ℂ) • W g) =
      ∑ g, ((mean (GroupBranch.slice f H g) - sign (side f) * M : ℝ) : ℂ) • W g := by
    simp only [centered, Complex.ofReal_sub, sub_smul, sum_sub_distrib,
      conditional_vector f H W hw]
  rw [he, ← endpoint_sum f H M hm]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun g _ => ?_)
  rw [norm_smul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]

variable (P : Table G A) {r : ℕ} {M : ℝ}

def BoundedMeans (f : G → Bool) (B M : ℝ) : Prop :=
  ∀ H : Subgroup G, bits H.index ≤ B → ∀ g, |mean (GroupBranch.slice f H g)| ≤ M

lemma feature_norm (a : A) {v : Fin (P.dim a) → ℂ} (hv : ‖WithLp.toLp 2 v‖ = 1)
    {B : ℝ} (hx : ∀ x : G, bits (fixer (P.rep a) (act (P.rep a) x v)).index ≤ B)
    (hm : BoundedMeans f B M) :
    ‖∑ g, (centered f M g : ℂ) • P.feat a g‖ ≤ (M - |mean f|) * Fintype.card G := by
  have h (x : G) :
      ‖∑ g, (centered f M g : ℂ) • point (P.rep a) v (g*x)‖ ≤
        (M - |mean f|) * Fintype.card G :=
    conditional_norm f _ _ (point_fix _ _ x) (fun g => (point_norm _ _ _).trans hv)
      (hm _ (hx x))
  have hn := (norm_nonneg _).trans (h 1)
  have hs := sum_le_sum (s := univ) fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2
  rw [frame_energy P a hv, sum_const, card_univ, nsmul_eq_mul] at hs
  exact (sq_le_sq₀ (norm_nonneg _) hn).mp
    (le_of_mul_le_mul_left hs (by positivity : (0:ℝ) < Fintype.card G))

theorem endpoint_block [Group.IsSolvable G] (hr : (productMatrix f).rank ≤ r)
    (a : A) (ha : a ∈ P.active (value f)) (hm : BoundedMeans f (biasCost r) M) :
    (∑ g, (sign (f g) - sign (side f) * M) * P.scalar f a g) ≤
      (M - |mean f|) * Fintype.card G * P.weight (value f) a := by
  obtain ⟨v,hv,hx⟩ := supported_vector P f hr a ha
  let S := ∑ g, (centered f M g : ℂ) • P.feat a g
  have he : (∑ g, (sign (f g) - sign (side f) * M) * P.scalar f a g) =
      (⟪S,P.hat a (value f)⟫_ℂ).re := by
    simp only [S, centered, sum_inner, inner_smul_left, Complex.conj_ofReal,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      scalar, component_apply, expand_apply]
  rw [he]
  exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (feature_norm f P a hv hx hm) (norm_nonneg _)))

end LogRank.Solvable
