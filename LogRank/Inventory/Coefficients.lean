module

public import LogRank.Inventory.Balance.Monomial
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Dimension-free coefficient ℓ¹ inequality

The ordinary square of a multivariate real or complex polynomial has
coefficient norm at least 2^(-40 d²) times the square of the original
coefficient norm. The variable type may be infinite. Only the finitely
many variables appearing in the polynomial are used.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset MvPolynomial

namespace LogRank

variable {V : Type}

/-- Sum of absolute values of the monomial coefficients. -/
def coefficientNorm {R : Type} [CommSemiring R] [Norm R] (p : MvPolynomial V R) : ℝ :=
  ∑ m ∈ p.support, ‖p.coeff m‖

private lemma coeff_as_sum (P : MvPolynomial V ℂ) (x : V →₀ ℕ) :
    (P * P).coeff x =
      ∑ e ∈ P.support ×ˢ P.support with e.1 + e.2 = x, P.coeff e.1 * P.coeff e.2 := by
  rw [coeff_mul]
  symm
  refine sum_subset (fun e he => mem_antidiagonal.mpr (mem_filter.mp he).2) ?_
  intro e he hn
  by_contra hh
  exact hn (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_support_iff.mpr (left_ne_zero_of_mul hh),
      mem_support_iff.mpr (right_ne_zero_of_mul hh)⟩, mem_antidiagonal.mp he⟩)

private lemma coefficientNorm_square (P : MvPolynomial V ℂ) :
    coefficientNorm (P ^ 2) = Balance.productNorm P.support P.coeff := by
  rw [sq, coefficientNorm, Balance.productNorm]
  simp_rw [← coeff_as_sum]
  have he (x) (hx : x ∉ Balance.sums P.support) : (P * P).coeff x = 0 := by
    rw [coeff_as_sum]
    refine sum_eq_zero fun i hi => ?_
    exact (hx (mem_image.mpr ⟨i, mem_filter.mp hi⟩)).elim
  exact sum_subset (fun x hx => by_contra fun hn => mem_support_iff.mp hx (he x hn))
    (fun x _ hx => norm_eq_zero.mpr (not_ne_iff.mp (mt mem_support_iff.mpr hx)))

theorem complex_coefficient_bound (d : ℕ) (hd : 1 ≤ d)
    (P : MvPolynomial V ℂ) (hP : P.totalDegree ≤ d) :
    coefficientNorm P ^ 2 ≤ (2 : ℝ) ^ (40 * d ^ 2) * coefficientNorm (P ^ 2) := by
  rw [coefficientNorm_square]
  have hi : Function.Injective (Finsupp.toMultiset (α := V)) := by
    intro f g h
    ext v
    rw [← Finsupp.count_toMultiset, h, Finsupp.count_toMultiset]
  refine Balance.monomial_bound d hd P.support _ hi P.coeff ?_
  intro i h
  rw [totalDegree_eq] at hP
  exact (le_sup (f := fun i => (Finsupp.toMultiset i).card) h).trans hP

private lemma coefficientNorm_ofReal (P : MvPolynomial V ℝ) :
    coefficientNorm (MvPolynomial.map Complex.ofRealHom P) = coefficientNorm P := by
  have hi : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
  simp only [coefficientNorm, support_map_of_injective P hi, coeff_map, Complex.ofRealHom_eq_coe,
    Complex.norm_real]

theorem real_coefficient_bound (d : ℕ) (hd : 1 ≤ d)
    (P : MvPolynomial V ℝ) (hP : P.totalDegree ≤ d) :
    coefficientNorm P ^ 2 ≤ (2 : ℝ) ^ (40 * d ^ 2) * coefficientNorm (P ^ 2) := by
  have hi : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
  have hs : (MvPolynomial.map Complex.ofRealHom P).totalDegree ≤ d := by
    rwa [totalDegree_eq, support_map_of_injective P hi, ← totalDegree_eq]
  have h := complex_coefficient_bound d hd (MvPolynomial.map Complex.ofRealHom P) hs
  rwa [coefficientNorm_ofReal, ← map_pow, coefficientNorm_ofReal] at h

end LogRank
