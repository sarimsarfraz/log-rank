module
public import LogRank.CubePower.Effect

/-! Restricting a signal to an event. The complement may have probability zero. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  {μ : Law X}


variable (μ : Law X) (A B : X → Prop)

lemma event_ac : (μ.condition A).AC μ := by
  by_cases h : 0 < μ.prob A
  · exact fun x hx => ((μ.condition_pos_iff _ h x).mp hx).1
  rw [Law.condition,dite_eq_right h]
  exact fun _ hx => hx

lemma event_mass (x : X) :
    μ.prob A * μ.condition A x = if A x then μ x else 0 := by
  rcases (μ.prob_nn A).eq_or_lt with h|h
  · rw [← h,zero_mul]
    split
    next hx => exact (μ.nn x).antisymm ((μ.prob_ge _ hx).trans h.ge)
    rfl
  rw [μ.condition_apply A h,mul_div_cancel₀ _ h.ne']

lemma event_prob :
    μ.prob A * (μ.condition A).prob B = μ.prob (fun x => A x ∧ B x) := by
  conv_lhs => arg 2; rw [Law.prob]
  conv_rhs => rw [Law.prob]
  simp only [mul_sum,mul_ite,event_mass,mul_zero]
  exact sum_congr rfl fun x _ => by split_ifs <;> tauto

lemma event_condition (h : 0 < μ.prob A) (hb : 0 < (μ.condition A).prob B) :
    (μ.condition A).condition B = μ.condition (fun x => A x ∧ B x) := by
  have ht := mul_pos h hb
  rw [event_prob] at ht
  apply Law.ext
  intro x
  rw [μ.condition_apply _ ht,(μ.condition A).condition_apply B hb,
    μ.condition_apply _ h,← event_prob]
  by_cases ha : A x <;> by_cases hb' : B x <;> simp [ha,hb']
  ring

lemma event_full : μ.prob (fun _ => True) = 1 := by
  simp only [Law.prob,ite_true,μ.total]

lemma event_expect (g : X → ℝ) :
    μ.prob A * (μ.condition A).E g = μ.E (fun x => if A x then g x else 0) := by
  simp only [Law.E,mul_sum,← mul_assoc,event_mass,ite_mul,mul_ite,zero_mul,mul_zero]

lemma event_split (g : X → ℝ) :
    μ.prob A * (μ.condition A).E g +
    μ.prob (fun x => ¬A x) * (μ.condition (fun x => ¬A x)).E g = μ.E g := by
  rw [event_expect,event_expect,← Law.E_add]
  exact μ.E_congr fun x _ => by by_cases hx : A x <;> simp [hx]

lemma event_add :
    μ.prob A + μ.prob (fun x => ¬A x) = 1 := by
  simpa only [Law.E_const,mul_one] using event_split μ A (fun _ => 1)

lemma event_kl (h : 0 < μ.prob A) : (μ.condition A).KL μ = -log (μ.prob A) := by
  rw [Law.KL,← (μ.condition A).E_const (-log (μ.prob A))]
  refine Law.E_congr _ ?_
  intro x hx
  obtain ⟨hh,hx'⟩ := (μ.condition_pos_iff _ h _).mp hx
  rw [μ.condition_apply _ h,ite_eq_left hx',log_div hh.ne' h.ne']
  ring

namespace Signal
variable {μ} (a : Signal μ ι)

def onEvent (A : X → Prop) : Signal (μ.condition A) ι :=
  ⟨a.v,fun x hx => a.unit x (event_ac μ A x hx)⟩

lemma event_abs : (a.onEvent A).ensemble.state.AC a.ensemble.state := by
  intro v hv
  rw [quad_state] at hv ⊢
  change μ.E (fun x => (a.v x ⬝ᵥ v)^2) = 0 at hv
  change (μ.condition A).E (fun x => (a.v x ⬝ᵥ v)^2) = 0
  rw [← (μ.condition A).E_const 0]
  apply Law.E_congr
  intro x hx
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (μ.nn i) (sq_nonneg (a.v i ⬝ᵥ v)))).mp hv x (mem_univ x))).resolve_left
      (event_ac μ A x hx).ne'

variable [DecidableEq ι]

lemma rel_onEvent : (a.onEvent A).ensemble.state.rel a.ensemble.state =
    -(a.onEvent A).H - (μ.condition A).E (a.ensemble.test a.ensemble.state.logM) := by
  rw [State.rel_eq,trace_mul_comm,← Ensemble.mean_test]
  rfl

lemma rel_complement :
    μ.prob A * (a.onEvent A).ensemble.state.rel a.ensemble.state +
    μ.prob (fun x => ¬ A x) * (a.onEvent (fun x => ¬ A x)).ensemble.state.rel a.ensemble.state =
    a.H - μ.prob A * (a.onEvent A).H -
      μ.prob (fun x => ¬ A x) * (a.onEvent (fun x => ¬ A x)).H := by
  rw [rel_onEvent,rel_onEvent]
  have he := event_split μ A (a.ensemble.test a.ensemble.state.logM)
  have hh : μ.E (a.ensemble.test a.ensemble.state.logM) = -a.H := by
    rw [show μ.E _ = _ from a.ensemble.mean_test _,trace_mul_comm,State.trace_log_self]
    rfl
  linarith

end Signal
end LogRank.CubePower
