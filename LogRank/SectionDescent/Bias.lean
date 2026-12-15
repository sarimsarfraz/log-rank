module

public import LogRank.SectionDescent.VectorCost

/-!
# Descent when the Fourier magnitude is bounded
-/

@[expose] public section
noncomputable section
namespace LogRank.SectionDescent
open GroupEntropy GroupEntropy.Table GroupBranch Solvable.High Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  {r : ℕ} {K B : ℝ}

namespace Scale

open Bounded Solvable
open scoped InnerProductSpace ComplexConjugate Matrix

variable (P : Table G A) (f : G → Bool)

/-- Testing the endpoint of the interval of conditional means against each
nonzero block controls the bias increment. -/
lemma endpoint (h : Scale r K) (hs : Sections.Small G (K^7)) (hr : (productMatrix f).rank ≤ r)
    {M : ℝ} (hM : M ≤ 1) (hm : BoundedMeans f (K^18) M) :
    gap f ≤ (M - |mean f|) * P.magnitude (value f) := by
  have hb (a : A) (ha : a ∈ P.active (value f)) :
      ∑ g, (sign (f g) - sign (side f) * M) * P.scalar f a g ≤
        (M - |mean f|) * Fintype.card G * P.weight (value f) a := by
    obtain ⟨v,hv,hx⟩ := h.vector hs P f hr a ha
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
  have hi := sum_le_sum hb
  rw [sum_comm, ← mul_sum, ← P.magnitude_active] at hi
  simp_rw [← mul_sum, P.scalar_sum, sub_mul, ← sq, sign_sq] at hi
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    GroupBranch.mean_sum] at hi
  have he : sign (side f) * M * (mean f * Fintype.card G) =
      M * |mean f| * Fintype.card G := by rw [← side_mean]; ring
  rw [he] at hi
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card G)
  unfold gap
  linarith only [hi, mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
    (abs_nonneg (mean f)) hM) (Nat.cast_nonneg (α := ℝ) (Fintype.card G))]

theorem bias (h : Scale r K) (hs : Sections.Small G (K^7)) (hr : (productMatrix f).rank ≤ r)
    {C : ℝ} (hl : P.magnitude (value f) ≤ C) :
    ∃ H : Subgroup G, bits H.index ≤ K^18 ∧ ∃ g : G,
      C * gap (GroupBranch.slice f H g) ≤ C * gap f - gap f := by
  obtain ⟨H,hH,g,hm⟩ := max_mean f (pow_nonneg h.pos.le 18)
  have hb := h.endpoint P f hs hr (mean_bound _) hm
  have hp : 0 < P.magnitude (value f) := zero_lt_one.trans_le (P.magnitude_one f)
  have hnn : 0 ≤ |mean (GroupBranch.slice f H g)| - |mean f| :=
    nonneg_of_mul_nonneg_left ((GroupBranch.gap_nn f).trans hb) hp
  have hi := hb.trans (mul_le_mul_of_nonneg_left hl hnn)
  refine ⟨H,hH,g,?_⟩
  unfold gap at hi ⊢
  linarith only [hi]

end Scale

end LogRank.SectionDescent
