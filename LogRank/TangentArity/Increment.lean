module
public import LogRank.TangentArity.Main

/-!
# Inverse theorem at a single entropy increment

The first logarithmic threshold here is additive. Only the last increment
is assumed large. The proof starts the same contradiction directly at
that increment, using monotonicity for later ones.
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy CubePower Real ScaleTransfer
open scoped Classical

namespace Cut

lemma schedule_increment {I : Type} [Fintype I] {C D K e : ℝ} {n L Lr : ℕ}
    (hK : 0 < K) (hD : 1 ≤ D) (he : 0 < e) (he' : e ≤ 1/10) (hC : 1 ≤ C)
    (hn : (2+D/e)^(height (degree C) L Lr) + log (2+(D+1)*log K) ≤ log (n:ℝ))
    (hk : ((2+D/e)*log (n:ℝ))^(height (degree C) L Lr) ≤ log K)
    (hd : K^(e/2000) ≤ (Fintype.card I:ℝ)) (hd' : (Fintype.card I:ℝ) ≤ K^D) :
    let r := D/e
    2 ≤ K ∧ ∃ p N, Schedule I C r (K^e) ((2+r)^(degree C)) n p N L Lr := by
  intro r
  have hr' : D ≤ r := le_div_self (by linarith only [hD]) he (by linarith only [he'])
  have hr := hD.trans hr'
  have ht : 2 ≤ 2+r := by linarith only [hr]
  change (2+r)^(height (degree C) L Lr) + _ ≤ _ at hn
  change ((2+r)*_)^_ ≤ _ at hk
  have hy := log_natCast_nonneg n
  have hz : 0 ≤ log K := le_trans (pow_nonneg (mul_nonneg (by linarith only [ht]) hy) _) hk
  have h₀ := log_nonneg (show 1 ≤ 2+log K by linarith only [hz])
  have h₁ := log_le_log (by linarith only [hz] : 0 < 2+log K)
    (add_le_add_right (le_mul_of_one_le_left hz (by linarith only [hD] : 1 ≤ D+1)) 2)
  have h₂ := le_self_pow₀ (by linarith only [ht] : 1 ≤ 2+r)
    (Nat.ne_of_gt (height_pos (degree C) L Lr))
  have hy' : 2 ≤ log (n:ℝ) := by linarith only [ht,h₀,h₁,h₂,hn]
  have hp : 2+r+log (n:ℝ) ≤ (2+r)*log (n:ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hy'),ht,hy']
  have hk' : 2 ≤ K := by
    have hq : 2 ≤ (2+r)*log (n:ℝ) := by linarith only [hp,ht,hy']
    exact ((hq.trans (le_self_pow₀ (by linarith only [hq])
      (Nat.ne_of_gt (height_pos (degree C) L Lr)))).trans hk).trans (log_le_self hK.le)
  have ha : ((2+r)^degree C)^100 ≤ log (n:ℝ) := by
    rw [← pow_mul]
    apply (pow_le_pow_right₀ (by linarith only [ht] : 1 ≤ 2+r)
      (show degree C * 100 ≤ height (degree C) L Lr by unfold height; omega)).trans
    linarith only [h₀,h₁,hn]
  have hb : 1 ≤ e*r := by unfold r; rwa [mul_div_cancel₀ _ he.ne']
  have hc := (pow_le_pow_left₀ (by linarith only [ht,hy] : 0 ≤ 2+r+log (n:ℝ)) hp _).trans hk
  obtain ⟨hf,p,N,v⟩ := levels hr C
  refine ⟨hk',p,N,v,hC,hf,ha,height_second hr hk' he hb hc,by positivity,?_,?_,?_⟩
  · rw [root_lower hk']
    exact hd
  · have hd₁ := (Real.one_le_rpow (by linarith only [hk'] : 1 ≤ K) (by positivity)).trans hd
    exact height_dim hk' hr hd₁
      (hd'.trans (rpow_le_rpow_of_exponent_le (by linarith only [hk']) hr'))
      (by linarith only [h₁,h₂,hn])
  · unfold r
    rw [quotient_power hk' he]
    exact hd'

end Cut


open Cut

set_option maxHeartbeats 900000 in
/-- The one-step entropy loss yields a real product witness with a precision
exponent depending only on the number of factors. The same polynomial degree
bounds the arity and the power in the cutoff on required tensor copies. -/
theorem inverse_increment :
    ∃ B H : ℕ, 1 ≤ B ∧ 1 ≤ H ∧
    ∀ {X U : Type} [Fintype X] [Fintype U] [DecidableEq U] {μ : Law X}
      (a : Signal μ U) {K D e : ℝ} {m : ℕ},
      0 < K → 1 ≤ D → 0 < e → e ≤ 1/10 →
      (2+D/e)^H + log (2+(D+1)*log K) ≤ log (m:ℝ) →
      ((2+D/e)*log (m:ℝ))^H ≤ log K →
      K^(e/2000) ≤ (Fintype.card U:ℝ) → (Fintype.card U:ℝ) ≤ K^D →
      a.ensemble.Isotropic 2 →
      (∀ j : ℕ, 1 ≤ j → j ≤ 2*⌈(m:ℝ)^((2+D/e)^B)⌉₊ → Scalar μ K e (a.copies j).v) →
      1.3*log (m:ℝ) ≤ a.H + (a.copies (m-1)).H - (a.copies m).H →
      ProductWitness a K D e m B 1200 := by
  obtain ⟨_,C,L,_,_,hC,_,_,_,hop,_,hm⟩ := ScaleCuts.all_estimates
  obtain ⟨Lr,hreg⟩ := ScaleTransfer.regularization
  refine ⟨degree C+1,height (degree C) L Lr,Nat.succ_pos _,height_pos _ _ _,?_⟩
  intro X U _ _ _ μ a K D e n hK hD he he' hn hk hd hd' hu hs hg
  obtain ⟨hK',p,N,h⟩ := schedule_increment hK hD he he' hC hn hk hd hd'
  have v := h.levels
  have hn' := large_nat h.large
  have hi : 1.3*log (n:ℝ) ≤ a.II (a.copies (n-1)) := by
    rw [Signal.II,H_succ,Nat.sub_add_cancel (show 1 ≤ n by omega)]
    exact hg
  have hr := v.dimension
  have hr' : 1 ≤ 2+D/e := by linarith only [hr]
  have hh := one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
    (show 0 ≤ (2+D/e)^(degree C+1) by positivity)
  have hQ : 1 ≤ ⌈(n:ℝ)^((2+D/e)^(degree C+1))⌉₊ := by
    exact_mod_cast hh.trans (Nat.le_ceil _)
  have ha := first_copy (hs 1 le_rfl (by omega))
  have hp := (h.size le_rfl).scope ha
  obtain ⟨t,ht,j,hj,hj',m,hm',hm'',hf⟩ :=
    signal_failure a (by omega) h.large hi v.final (A := stride) (fun t ht =>
      hp.information (by exact_mod_cast (show t+1 ≤ _ from ht)))
  have hb := count_index h.large hr rfl (h.index ht.le) hm''
  have hv := h.budget ht.le hj hj' hm' hm''
  rw [← root_power hK'] at hv
  have hq := v.bounded.trans (pow_le_pow_right₀ hr' (Nat.le_succ (degree C)))
  by_contra hno
  exact hf (recurrence_step (right_of_grouping grouping) hv hop hm hreg hu
    (scalar_rebase ha) (scalar_rebase (hs m hm' (by omega))) (failure hno hK hq hb)
    ((h.size ht.le).scope ha) (h.charge_bound ht.le))

end LogRank.TangentArity

#print axioms LogRank.TangentArity.inverse_increment
