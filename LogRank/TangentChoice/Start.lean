module
public import LogRank.TangentChoice.Schedule

/-! Constructing the schedule from the two input inequalities. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

variable {I : Type} [Fintype I] {C D K e : ℝ} {n p N L Lr : ℕ}

theorem schedule (hK : 2 ≤ K) (hD : 1 ≤ D) (he : 0 < e) (he' : e ≤ 1/10)
    (hC : 1 ≤ C)
    (hn : (2+D/e+log (2+log K))^(height (degree C) L Lr) ≤ log (n:ℝ))
    (hk : (2+D/e+log (n:ℝ))^(height (degree C) L Lr) ≤ log K)
    (hd : K^(e/2000) ≤ (Fintype.card I:ℝ)) (hd' : (Fintype.card I:ℝ) ≤ K^D) :
    let r := D/e
    ∃ p N, Schedule I C r (K^e) ((2+r)^(degree C)) n p N L Lr := by
  intro r
  have hK₁ : 1 ≤ K := by linarith only [hK]
  have hK₀ : 0 < K := by linarith only [hK]
  have hr' : D ≤ r := le_div_self (by linarith only [hD]) he (by linarith only [he'])
  have hr := hD.trans hr'
  obtain ⟨hb,p,N,v⟩ := levels hr C
  obtain ⟨hf,hg⟩ := height_first hr hK hn
  have hh : 1 ≤ e*r := by unfold r; rwa [mul_div_cancel₀ _ he.ne']
  refine ⟨p,N,v,hC,hb,hf,height_second hr hK he hh hk,by positivity,?_,?_,?_⟩
  · rw [root_lower hK]
    exact hd
  · have hd₁ := (Real.one_le_rpow hK₁ (by positivity)).trans hd
    exact height_dim hK hr hd₁ (hd'.trans (rpow_le_rpow_of_exponent_le hK₁ hr')) hg
  · unfold r
    rw [quotient_power hK he]
    exact hd'
end LogRank.TangentArity.Cut
