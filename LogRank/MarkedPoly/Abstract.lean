module

public import LogRank.MarkedPoly.Compare

/-!
# Contradiction from the marked coefficient polynomial

The tensor product test costs at most four to the power D in second
moment. After removing unlisted pairs the short list and the number
of mark partitions cost at most exp(3D). Both fit comfortably within
the assumed exp(−20D) error.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {A M Ω B Δ : Type} [Fintype A] [AddCommMonoid A] [Fintype M] [Fintype Ω]
  [Fintype Δ] [Nonempty Δ]

private theorem four_cost (D : ℕ) : (4:ℝ)^D ≤ exp (2*D) := by
  have h₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have h₄ : 4 ≤ exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith only [h₂]
  rw [mul_comm,exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) h₄ _

private theorem small_cost {D : ℕ} {L : ℝ} (hD : 10 ≤ (D:ℝ)) (hL : 100*(D:ℝ) ≤ L) :
    2 * exp (2*D + L/5) * 4^D * exp (-3*L) ≤ exp (-20*(D:ℝ)) := by
  have h₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
      (four_cost D) (by positivity) (by positivity)) (exp_pos _).le) ?_
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [hD,hL]

private theorem price {D : ℕ} :
    2 * exp (3*D) * 4^D * (7 * exp (-20*(D:ℝ))) ≤ 14 * exp (-15*(D:ℝ)) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (four_cost D) (by positivity)) (by positivity)) ?_
  rw [show -15*(D:ℝ) = 3*D+2*D + -20*D by ring,exp_add,exp_add]
  exact le_of_eq (by ring)

private theorem signal_price {D : ℕ} :
    2 * exp (-20*(D:ℝ)) + 2 * exp (D:ℝ) * (2 * (4^D+1) * exp (-20*(D:ℝ))) ≤
      10 * exp (-15*(D:ℝ)) := by
  have hh : (4:ℝ)^D+1 ≤ 2 * exp (2*D) := by
    linarith only [four_cost D,one_le_exp (by positivity : (0:ℝ) ≤ 2*D)]
  have he : 2 * exp (D:ℝ) * (2 * (4^D+1) * exp (-20*(D:ℝ))) ≤ 8 * exp (-17*(D:ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh zero_le_two) (exp_pos _).le)
      (by positivity : 0 ≤ 2 * exp (D:ℝ))) ?_
    rw [show -17*(D:ℝ) = D + 2*D + -20*D by ring,exp_add,exp_add]
    exact le_of_eq (by ring)
  have h₁ : exp (-20*(D:ℝ)) ≤ exp (-15*(D:ℝ)) :=
    exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) D])
  have h₂ : exp (-17*(D:ℝ)) ≤ exp (-15*(D:ℝ)) :=
    exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) D])
  linarith only [he,h₁,h₂]

/-- No uniform finite tests admit the listed record, coupling and cancellation estimates. -/
theorem impossible {S : Scheme A M Ω B Δ} {D : ℕ} {L : ℝ} (h : S.Estimates D L) : False := by
  have hcost := small_cost h.big h.scale
  have hs := (Scheme.proxy_upper h).trans signal_price
  have hl : exp (-20*(D:ℝ)) ≤ exp (-15*(D:ℝ)) :=
    exp_le_exp.mpr (by linarith only [h.big])
  have ht : exp (-15*(D:ℝ)) ≤ 1/151 := by
    rw [neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [h.big,add_one_le_exp (15*(D:ℝ))])
  linarith only [Scheme.lower h,Scheme.upper h,hcost,hs,hl,ht,price (D := D)]

end LogRank.MarkedPoly
