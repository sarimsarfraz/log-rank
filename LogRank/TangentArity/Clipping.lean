module
public import LogRank.TangentArity.Pressure
public import LogRank.TangentArity.Scope
public import LogRank.PowersBlocks.Trace

/-! Clipping the pinched ratio via a single rare projective effect. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks Matrix Finset Real CubePower
open PowersBlocks.Second
open scoped Classical Matrix

def upper (U : ℝ) : Outcome U := Fin.last _

lemma upper_score {U : ℝ} : U/8 ≤ score (upper U) + 1 :=
  (Nat.lt_floor_add_one _).le

lemma clip_strict {U x c : ℝ} (h : x ≤ c) :
    x ≤ score (clip U x) + 1 + c*(if clip U x = upper U then 1 else 0) := by
  split
  · have h₀ : 0 ≤ score (clip U x) := Nat.cast_nonneg _
    linarith
  · next h' =>
    have hl : ⌊x⌋₊ ≤ ⌊U/8⌋₊ := by
      by_contra! ha
      exact h' (Fin.ext (min_eq_right ha.le))
    simp only [score,clip,min_eq_left hl,mul_zero,add_zero]
    exact (Nat.lt_floor_add_one x).le

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (ρ : State (ι × κ))

lemma clipped_slack {U L S : ℝ} (hL : 0 < L) (hs : slack ρ + 10 ≤ L) (hS : 0 < S)
    (hd : log (Fintype.card ι:ℝ) ≤ S) (hc : (meter ρ U).mass ρ (upper U) ≤ 1/S) :
    slack ρ ≤ ((meter ρ U).law ρ).E score + log (2*(L+1)) + 6 := by
  have h₁ : (p ρ).E (bonus ρ) = (p ρ).E (fun z => log (ratio ρ z)) := by
    rw [mean_ratio ρ (dimension_first ρ)]
    unfold bonus
    rw [Law.E_sub,Law.E_add,Law.E_const,Law.E_log]
    ring
  have h₂ := pricing ρ hL hs
  rw [h₁] at h₂
  let q := (meter ρ U).law ρ
  have h₃ : (p ρ).E (fun z => log (ratio ρ z)) ≤
      q.E (fun l => score l + 1 + 2*S*(if l = upper U then 1 else 0)) := by
    unfold q meter
    rw [Compression.test_law,Law.E_push]
    refine Law.E_mono (p ρ) fun z hz => clip_strict (U := U) (c := 2*S) (x := log (ratio ρ z)) ?_
    simpa using cost ρ (d := 1) (U := S) (dimension_first ρ) (by simpa using hd) z hz
  have he : q.E (fun l => if l = upper U then 1 else 0) ≤ 1/S := by
    simp only [Law.E,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    exact hc
  rw [Law.E_add,Law.E_add,Law.E_const,Law.E_mul_left] at h₃
  have h₄ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*S)
  rw [mul_one_div,mul_div_cancel_right₀ _ hS.ne'] at h₄
  change slack ρ ≤ q.E score + _ + _
  linarith only [h₂,h₃,h₄]

variable {X : Type} [Fintype X] {μ : Law X}

lemma top_reference (a : Signal μ ι) (b : Signal μ κ) {U M : ℝ}
    (hi : a.ensemble.Isotropic 2) (hm : 0 < M) (hu : log (2*M)+1 ≤ U/8) :
    ((meter (a.prod b).ensemble.state U).F (upper U) *
      (a.independent b).ensemble.state.A).trace ≤ 1/M := by
  let R := (a.prod b).ensemble.state
  let J := (meter R U).F (upper U)
  rw [← TangentStates.independent]
  refine μ.E_le_of_forall_le fun z hz => ?_
  have hc : Contractive J := (meter R U).contractive _
  rw [← a.ensemble.mean_test]
  refine (hi _ (hc.fixRight (b.unit z hz)).1).trans ?_
  rw [fixRight_trace]
  have hd := dimension_first R
  have hdx : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr hd
  have h₀ : exp (-score (upper U)) ≤ 1/(2*M) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((exp_log (by positivity : 0 < 2*M)).symm.le.trans
        (exp_le_exp.mpr (by linarith only [hu,upper_score (U := U)])))
  have h₁ := (trace_budget R hd (upper U) (b.v z) (b.unit z hz)).trans
    (mul_le_mul_of_nonneg_left h₀ hdx.le)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    hdx.le).trans_eq ?_
  field_simp

end LogRank.TangentArity

