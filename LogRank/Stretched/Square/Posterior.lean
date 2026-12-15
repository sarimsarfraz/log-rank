module
public import LogRank.Stretched.Square.Monomial
public import LogRank.Heat.RowsMass

/-!
# Posterior pair weights and convolution

The weight for each ordered pair factors as its product weight times
a nonnegative factor depending only on the sum. The mean of this
factor is at most one, including when some totals are impossible.
-/

@[expose] public section
noncomputable section
namespace LogRank.Stretched.Square
open Heat Entropy Entropy.Law Finset
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] (η : Law G)
  {σ χ : G → ℂ} (hσ : ∀ a, ‖σ a‖ = 1) (hχ : ∀ a, ‖χ a‖ = 1)
  (hadd : ∀ a b, χ (a + b) = χ a * χ b)

def actual (σ χ : G → ℂ) (n : ℕ) (q : G) (p : G × G) : ℂ :=
  (Rows.b η n q p.1 p.2 : ℂ) * (σ p.1 * χ p.1 * (σ p.2 * χ p.2))

include hσ hχ in
lemma actual_norm (n : ℕ) (q : G) (p : G × G) :
    ‖actual η σ χ n q p‖ = Rows.b η n q p.1 p.2 := by
  simp only [actual, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Rows.b_nn η _ _ _ _), hσ, hχ, mul_one]

include hσ hχ in
lemma disparity (n : ℕ) (q : G) :
    (∑ p, ‖independent η σ χ n q p - actual η σ χ n q p‖) = Rows.gap η n q := by
  rw [Fintype.sum_prod_type, Rows.gap]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  have he : independent η σ χ n q (a,c) - actual η σ χ n q (a,c) =
      ((Rows.p η n q a * Rows.p η n q c - Rows.b η n q a c : ℝ) : ℂ) *
        (σ a * χ a * (σ c * χ c)) := by
    simp only [independent, single, actual, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  rw [he, abs_sub_comm]
  simp only [norm_mul, hσ, hχ, mul_one, Complex.norm_real, Real.norm_eq_abs]

def ratio (n : ℕ) (q s : G) : ℝ :=
  η.walk (n - 2) (q - s) / η.walk n q

lemma ratio_nn (n : ℕ) (q s : G) : 0 ≤ ratio η n q s :=
  div_nonneg ((η.walk _).nn _) ((η.walk _).nn _)

lemma E_ratio (n : ℕ) (s : G) :
    (η.walk n).E (fun q => ratio η n q s) ≤ 1 := by
  calc
    _ ≤ ∑ q, η.walk (n - 2) (q - s) := by
      refine sum_le_sum fun q _ => ?_
      by_cases h : η.walk n q = 0
      · rw [h, zero_mul]
        exact (η.walk _).nn _
      change η.walk n q * ratio η n q s ≤ _
      rw [ratio, mul_div_cancel₀ _ h]
    _ = 1 := ((Equiv.subRight s).sum_comp (η.walk (n - 2))).trans (η.walk _).total

include hadd in
lemma coeff_actual (σ : G → ℂ) (n : ℕ) (q s : G) :
    coeff univ (fun p : G × G => p.1 + p.2) (actual η σ χ n q) s =
    (ratio η n q s : ℂ) * χ s * convSq (fun a => (η a : ℂ) * σ a) s := by
  rw [coeff, sum_filter, Fintype.sum_prod_type, convSq, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (s - a)]
  · have hs : a + (s - a) = s := by abel
    have hc : χ s = χ a * χ (s - a) := (congrArg χ hs.symm).trans (hadd a (s - a))
    simp only [hs, ite_true, actual, Rows.b, ratio, show q - a - (s - a) = q - s by abel,
      hc, Complex.ofReal_div, Complex.ofReal_mul]
    ring
  · intro c _ h
    exact ite_eq_right (fun he => h (by rw [← he, add_sub_cancel_left]))
  · exact fun h => (h (mem_univ _)).elim

include hχ hadd in
lemma E_mass_actual (σ : G → ℂ) (n : ℕ) :
    (η.walk n).E (fun q => mass univ (fun p : G × G => p.1 + p.2) (actual η σ χ n q)) ≤
    ∑ s, ‖convSq (fun a => (η a : ℂ) * σ a) s‖ := by
  unfold mass
  rw [E_sum_finset _ _ (fun s q =>
    ‖coeff univ (fun p : G × G => p.1 + p.2) (actual η σ χ n q) s‖)]
  refine sum_le_sum fun s _ => ?_
  set c := ‖convSq (fun a => (η a : ℂ) * σ a) s‖
  calc
    _ = (η.walk n).E (fun q => c * ratio η n q s) := by
      refine E_congr _ fun q _ => ?_
      rw [coeff_actual η hadd, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ratio_nn η _ _ _), hχ, mul_one, mul_comm]
    _ ≤ c := by
      rw [E_mul_left]
      exact mul_le_of_le_one_right (norm_nonneg _) (E_ratio η n s)

end LogRank.Stretched.Square
