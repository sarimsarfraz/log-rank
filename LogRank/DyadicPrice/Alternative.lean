module
public import LogRank.DyadicPrice.Threshold

/-! A quantitative high-bias or short-square alternative at the square-root scale. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {r N : ℕ} {L : ℝ} {f : G → Bool} {w : Law (freq f)}

lemma remove_delta [DecidableEq G] (g : G → ℝ) (c : ℝ) :
    ∑ x, (g x)^2 ≤ 2*(∑ x, (g x - (if x = 0 then c else 0))^2) + 2*c^2 := by
  have h (x : G) : (g x)^2 ≤ 2*(g x - (if x = 0 then c else 0))^2 +
      (if x = 0 then 2*c^2 else 0) := by
    split <;> nlinarith [sq_nonneg (g x - 2*c),sq_nonneg (g x)]
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum]
  simp

lemma absorb_delta (hL : 1000 ≤ L) :
    2*(192*L / L^8) + 2*(64/L^4)^2 ≤ 400/L^7 := by
  have hp : 0 < L := by linarith
  field_simp
  linarith only [hL]

def shortSquare (f : G → Bool) (w : Law (freq f)) (N : ℕ) (h : freq f) :=
  ∑ a ∈ shortList (spectrum f) w N h, signed f w N a * signed f w N (h-a)

/-- At the threshold, small signed squares are necessary unless the sign
already has almost all Fourier mass at the trivial frequency. -/
theorem SignedEstimates.alternative (e : SignedEstimates f w N r L)
    (hL : 1000 ≤ L) (hr : 672*log (2*(r:ℝ)) ≤ log L^2) :
    (∀ h, ((shortList (spectrum f) w N h).card:ℝ) ≤ 4*L) ∧
    (1 - spectrum f 0 ≤ 1/L^2 ∨
      (1 / Z (spectrum f) w N ≤ 64/L^4 ∧
       (∀ a, tilt (spectrum f) w N a ≤ 64/L^4) ∧
       ∑ h, shortSquare f w N h ^ 2 ≤ 400/L^7)) := by
  have hp : 0 < L := by linarith
  have hb := budget_le hL hr
  refine ⟨fun h => (e.count h).trans (mul_le_mul_of_nonneg_left hb (by norm_num)),?_⟩
  rcases mass_or_small (Z_pos _ _ _) hp e.bias with h|hz
  · exact Or.inl h
  refine Or.inr ⟨hz,fun a => ?_,?_⟩
  · by_cases h : a = 0
    · rw [h,tilt_apply,price_zero,exp_zero,mul_one]
      exact (div_le_div_of_nonneg_right ((spectrum f).le_one _) (Z_pos _ _ _).le).trans hz
    refine (e.atom _ h).trans ?_
    have h₄ : 3 ≤ L^4 := (show 3 ≤ L by linarith).trans (le_self_pow₀ (by linarith) (by decide))
    field_simp
    linarith only [h₄]
  · refine (remove_delta (shortSquare f w N) (1/Z (spectrum f) w N)).trans ?_
    refine le_trans ?_ (absorb_delta hL)
    refine add_le_add (mul_le_mul_of_nonneg_left (e.residual.trans ?_) (by norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := Z_pos (spectrum f) w N; positivity)
        hz _) (by norm_num))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity)

end LogRank.Dyadic
