module
public import LogRank.DyadicApprox.Main
public import LogRank.DyadicMoments.Endpoint

/-! Quantitative obstructions for nonconstant regular signs. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Park Moments

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {L B z mass active loss : ℝ}

lemma sqrt_minimum {c s : ℝ} (hc : 0 < c) (h : 1/2 ≤ c*√s) :
    1/(4*c^2) ≤ s := by
  have h₁ : 0 < √s := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h) hc.le
  have h₂ := Real.sqrt_pos.mp h₁
  rw [div_le_iff₀ (by positivity)]
  have ht := pow_le_pow_left₀ (by norm_num) h 2
  rw [mul_pow,Real.sq_sqrt h₂.le] at ht
  linarith only [ht]

lemma necessary_arith (hL : 1000 ≤ L) (hB : 0 < B) (hu : B ≤ L)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    (h₁ : 1 - z^2 ≤ 28*B/L^4 + 8*B*mass)
    (h₂ : 1 - z^2 ≤ 28*B/L^4 + 4*B*√active)
    (h₃ : 1 - z^2 ≤ 28*B/L^4 + 2*B*√loss) :
    1/(16*B) ≤ mass ∧ 1/(64*B^2) ≤ active ∧ 1/(16*B^2) ≤ loss := by
  have hp : 0 < L := by linarith
  have hh : 28*B/L^4 ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    refine (show 28*B*4 ≤ L^2 by
      linarith only [hu,hp,mul_le_mul_of_nonneg_right hL hp.le]).trans ?_
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have ht : 1/2 ≤ 1 - z^2 - 28*B/L^4 := by
    linarith only [hh,pow_le_pow_left₀ hz hz' 2]
  refine ⟨?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h₁,ht]
  · rw [show 64*B^2 = 4*(4*B)^2 by ring]
    exact sqrt_minimum (by positivity) (by linarith only [h₂,ht])
  · rw [show 16*B^2 = 4*(2*B)^2 by ring]
    exact sqrt_minimum (by positivity) (by linarith only [h₃,ht])

end LogRank.Dyadic
