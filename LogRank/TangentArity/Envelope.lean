module
public import LogRank.TangentArity.Selector

/-! From a good point to a bound on the entire polynomial. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
  {f : (A → I) → ℂ} {H R : ℝ} {y : I → ℂ}

def Pure (f : (A → I) → ℂ) (H : ℝ) : Prop :=
  ∀ x : Ball I, ‖poly f x.val‖ ≤ H

omit [DecidableEq I] in
lemma radial (u : I → ℂ) : ∃ x : Ball I, (cnorm u:ℂ) • x.val = u := by
  refine ⟨⟨unitDual (star u),dual_le _⟩,?_⟩
  simp only [unitDual,cnorm_star,star_star]
  rcases (cnorm_nn u).eq_or_lt with h|h
  · simp only [cnorm_eq_zero.mp h.symm,cnorm_zero,Complex.ofReal_zero,zero_smul]
  exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h.ne') _

lemma part_scale (f : (A → I) → ℂ) (S : Finset A) (x y : I → ℂ) (c : ℂ) :
    poly (jet f S (c • x)) y = c^(Fintype.card A-S.card) * poly (jet f S x) y := by
  rw [jet_poly,jet_poly,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_compl]
  ring

lemma Good.all (h : Good f H R y) (hp : Pure f H) (S : Finset A) (x : Ball I) :
    ‖poly (jet f S x.val) y‖ ≤ H*R^S.card := by
  rcases S.eq_empty_or_nonempty with hs|hs
  · rw [hs,card_empty,pow_zero,mul_one,jet_empty]
    exact hp x
  exact h S hs x

theorem Good.envelope (h : Good f H R y) (hp : Pure f H) (z : I → ℂ) :
    ‖poly f z‖ ≤ H*(R+cnorm (z-y))^Fintype.card A := by
  obtain ⟨x,hx⟩ := radial (z-y)
  have he : z = (cnorm (z-y):ℂ) • x.val + y := by rw [hx,sub_add_cancel]
  conv_lhs => rw [he,poly_add]
  refine (norm_sum_le _ _).trans ?_
  have hb := sum_pow_mul_eq_add_pow R (cnorm (z-y)) (univ : Finset A)
  rw [powerset_univ,card_univ] at hb
  rw [← hb,mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [part_scale,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (cnorm_nn _)]
  refine (mul_le_mul_of_nonneg_left (h.all hp S x) (pow_nonneg (cnorm_nn _) _)).trans
    (le_of_eq ?_)
  ring

end LogRank.TangentArity.Transport

