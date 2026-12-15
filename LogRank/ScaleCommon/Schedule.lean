module
public import LogRank.ScaleCommon.Inputs

/-! Multi-field schedule with the logarithmic dependence on the number of fields. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCommon
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers ScalePass

variable {α C E K U H δ : ℝ} {n d m i j k : ℕ}

lemma allowance (hu : 1 ≤ U) (hi : 1 ≤ i) (j d : ℕ)
    (hk : (steps k:ℝ) ≤ 1800*log (2+n:ℝ)) :
    level ((2+(((n+d)^2:ℕ):ℝ))^i) U (steps k) ^ j ≤
      (2+n+d:ℝ)^(price (2*i) j * log (2+n:ℝ)) * U^(price (2*i) j) := by
  have hl : 0 ≤ log (2+(((n+d)^2:ℕ):ℝ)) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ((n+d)^2)])
  have hr : 0 ≤ log (2+n:ℝ) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [level,mul_pow]
  have ht : U^j ≤ U^(price (2*i) j) := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hu (price_le (by omega))
  refine mul_le_mul ?_ ht (by positivity) (by positivity)
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_pow,
    log_rpow (by positivity),price]
  push_cast
  have hv := mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ (j:ℝ)*i*log (2+(((n+d)^2:ℕ):ℝ)))
  have hw := mul_le_mul_of_nonneg_left (log_base n d)
    (by positivity : 0 ≤ (j:ℝ)*i*log (2+n:ℝ))
  push_cast at hv hw
  linarith only [hv,hw]

def MixedSchedule (α C : ℝ) : Prop :=
  ∀ {n d : ℕ} {K H δ : ℝ},
    9 ≤ n → 2 ≤ K → 1 ≤ H → 0 < δ → δ < 1 →
    threshold C n d H δ ≤ log K →
    Program replacementCheck K (K^α) n (weightLimit n d) (2*H) δ (K^(1/4:ℝ))

theorem schedule : ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 1 ≤ C ∧ MixedSchedule α C := by
  obtain ⟨α,E,L,hE⟩ := all_estimates
  obtain ⟨J,hJ⟩ := regularization
  obtain ⟨i,hi,hpoly⟩ := polynomial α E
  have ha := hE.2.1
  unfold gaugeRate base at ha
  have he : 1 ≤ price (2*i) (L+J+10) :=
    le_trans (by exact_mod_cast (show 1 ≤ L+J+10 by omega)) (price_le (by omega))
  refine ⟨α,price (2*i) (L+J+10),hE.1,by linarith only [ha],he,?_⟩
  intro n d K H δ hn hk hh hδ hδ' hcost
  obtain ⟨hb,hs,hg,hα,hc⟩ := hpoly ((n+d)^2)
  let A := (2+(((n+d)^2:ℕ):ℝ))^i
  have ha' : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 10000).trans hb
  let s : Stage :=
    ⟨K,A^3,α,E,1/A^100,L,J,hk,one_le_pow₀ ha',
      one_div_pos.mpr (pow_pos (zero_lt_one.trans_le ha') _),
      one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ ha') |>.trans (by norm_num),hE,hJ⟩
  have g : Shape s (weightLimit n d) A := ⟨hb,hs,hg,hα,hc,rfl,rfl⟩
  obtain ⟨hu,hW,hδi⟩ := input_logs hh hδ hδ'
  obtain ⟨k,hk',hsteps⟩ := iterations hn
  have ht := allowance hu hi (L+J+10) d hsteps
  exact g.program k hk' hn (high n d) hu (by linarith only [hh]) hδ hW hδi
    (ht.trans hcost) (cost_le s (high n d))

end LogRank.ScaleCommon
