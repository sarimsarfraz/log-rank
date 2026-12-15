module
public import LogRank.Norm
public import LogRank.SwapSpec

/-! Exact cancellation in the convolution square of Boolean Fourier coefficients. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace LogRank
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma sign_convolution (f : G → Bool) (h : AddChar G ℂ) :
    convSq (coeff f) h = if h = 0 then 1 else 0 := by
  have hsq (x : G) : (sign true : ℂ) = ∑ h, convSq (coeff f) h * h x := by
    simp_rw [convSq, sum_mul]
    rw [sum_comm]
    have ht (s : AddChar G ℂ) :
        (∑ h : AddChar G ℂ, coeff f s * coeff f (h - s) * h x) =
          coeff f s * s x * (∑ t, coeff f t * t x) := by
      rw [← Equiv.sum_comp (Equiv.addRight s), mul_sum]
      exact sum_congr rfl fun t _ => by
        simp only [Equiv.coe_addRight, add_sub_cancel_right, AddChar.add_apply]
        ring
    simp_rw [ht]
    rw [← sum_mul, ← fourier_inversion_full, ← sq, ← Complex.ofReal_pow, sign_sq]
    simp [sign]
  rw [← coeff_of_expansion (fun _ => true) _ hsq, coeff]
  simp only [sign, ↓reduceIte, Complex.ofReal_one, one_mul, ← map_sum, AddChar.sum_eq_ite]
  split_ifs <;> simp [Fintype.card_ne_zero]

def scaled (f : G → Bool) (s : AddChar G ℂ) : ℂ := coeff f s / spectralNorm f

lemma norm_scaled (f : G → Bool) (s : AddChar G ℂ) :
    ‖scaled f s‖ = ‖coeff f s‖ / spectralNorm f := by
  have hv : 0 ≤ spectralNorm f := zero_le_one.trans (spectralNorm_one_le f)
  rw [scaled, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]

lemma scaled_norm_sum (f : G → Bool) : ∑ s, ‖scaled f s‖ = 1 := by
  simp_rw [norm_scaled]
  rw [← sum_div]
  exact div_self (zero_lt_one.trans_le (spectralNorm_one_le f)).ne'

lemma scaled_support (f : G → Bool) (s : AddChar G ℂ) :
    s ∈ support f ↔ scaled f s ≠ 0 := by
  have hn := (zero_lt_one.trans_le (spectralNorm_one_le f)).ne'
  simp [scaled, hn]

lemma scaled_convolution (f : G → Bool) :
    ∑ h, ‖convSq (scaled f) h‖ = 1 / (spectralNorm f) ^ 2 := by
  have he (h : AddChar G ℂ) : convSq (scaled f) h =
      convSq (coeff f) h / ((spectralNorm f : ℂ) ^ 2) := by
    simp only [convSq, scaled, div_mul_div_comm, ← sq, sum_div]
  have hv : 0 ≤ spectralNorm f := zero_le_one.trans (spectralNorm_one_le f)
  rw [sum_eq_single (0 : AddChar G ℂ)]
  · simp [he, sign_convolution, abs_of_nonneg hv]
  · intro h _ hn
    simp [he, sign_convolution, hn]
  · simp

/-- At large norm the inverse theorem forces failure of the selector bound. -/
lemma fail_noFold {d : ℕ} {K δ : ℝ} (f : G → Bool) (hδ : 0 < δ)
    (hhigh : 1 / δ < spectralNorm f)
    (hr : (sparsity f : ℝ) ≤ K ^ d)
    (hi : ∀ (A : Type) [Fintype A] [AddCommGroup A] (a : A → ℂ) (S : Finset A),
      (∑ s, ‖a s‖) = 1 → (∀ s, s ∈ S ↔ a s ≠ 0) → (S.card : ℝ) ≤ K ^ d →
      NoFold (fun s => ‖a s‖) S K → δ ≤ ∑ h, ‖convSq a h‖) :
    ¬ NoFold (fun s => ‖scaled f s‖) (support f) K := by
  intro h
  have he := hi _ (scaled f) (support f) (scaled_norm_sum f) (scaled_support f) hr h
  rw [scaled_convolution] at he
  have h1 := spectralNorm_one_le f
  have h2 : 1 / δ < spectralNorm f ^ 2 := hhigh.trans_le (by nlinarith)
  exact (not_lt_of_ge he) ((div_lt_iff₀ (by positivity : 0 < spectralNorm f ^ 2)).2
    ((div_lt_iff₀ hδ).mp h2 |>.trans_eq (mul_comm _ _)))

end LogRank
