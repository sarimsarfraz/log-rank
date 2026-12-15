module
public import LogRank.TangentStates.Obstruction
public import LogRank.CubePower.Events

/-! How conditioning affects a test with small reference probability. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

omit [DecidableEq ι] [DecidableEq κ] in
lemma change_average {A : X → Prop} {g : X → ℝ} {t u : ℝ} (hp : 0 < μ.prob A)
    (ht : 0 ≤ t) (hg : ∀ x, 0 < μ x → g x ≤ 1)
    (hu : μ.prob (fun x => t < g x) ≤ u * μ.prob A) :
    (μ.condition A).E g ≤ t + u := by
  apply le_of_mul_le_mul_left _ hp
  rw [event_expect,mul_add,mul_comm _ u]
  refine le_trans ?_ (add_le_add le_rfl hu)
  rw [Law.prob_E,Law.prob_E,← Law.E_mul_right,← Law.E_add]
  refine μ.E_mono fun x hx => ?_
  split <;> split <;> simp only [zero_mul,one_mul] <;> linarith [hg x hx]

lemma cap_selected (a : Signal μ ι) {k D τ δ K R : ℝ} {S B : X → Prop}
    (hc : a.ensemble.Cap 2 1 k)
    (hτ : 0 < τ) (hδ : 0 < δ)
    (hs : τ ≤ μ.prob S) (hb : 0 < (μ.condition S).prob B)
    (hk : -log ((μ.condition S).prob B) ≤ K*R)
    (ht : 2/D + δ + δ ≤ τ^2/8)
    (hu : 2 * exp (-1*k*δ^2) ≤ δ * (τ * exp (-(K*R))))
    (W : Mat ι) (hw : Contractive W) (hm : (W * a.ensemble.state.A).trace ≤ 2/D) :
    ((μ.condition S).condition B).E (fun x => quad W (a.v x)) ≤ τ^2/8 := by
  have hs' := hτ.trans_le hs
  rw [event_condition μ S B hs' hb]
  have hp := mul_pos hs' hb
  rw [event_prob] at hp
  have he : a.ensemble.μ.E (a.ensemble.test W) ≤ 2/D := (a.ensemble.mean_test W).le.trans hm
  have hn : 0 ≤ a.ensemble.μ.E (a.ensemble.test W) :=
    (a.ensemble.mean_test W).symm ▸ psd_pair hw.1 a.ensemble.state.psd
  refine le_trans (change_average (g := a.ensemble.test W) hp (add_nonneg hn hδ.le)
    (fun x hx => (hw.le _).trans_eq (a.unit x hx)) ?_) ((add_le_add
      (add_le_add he le_rfl) le_rfl).trans ht)
  refine (hc W hw δ hδ).trans (hu.trans ?_)
  rw [← event_prob]
  have h₁ : exp (-(K*R)) ≤ (μ.condition S).prob B := by
    exact (exp_le_exp.mpr (neg_le.mp hk)).trans_eq (exp_log hb)
  exact mul_le_mul_of_nonneg_left (mul_le_mul hs h₁ (exp_pos _).le hs'.le) hδ.le

omit [DecidableEq κ] in
lemma independent (a : Signal μ ι) (b : Signal μ κ) (F : Mat (ι × κ)) :
    μ.E (fun z => (fixRight F (b.v z) * a.ensemble.state.A).trace) =
      (F * (a.independent b).ensemble.state.A).trace := by
  rw [← (a.independent b).ensemble.mean_test]
  change _ = (μ.samples Bool).E fun w => quad F (pairVec (a.v (w true)) (b.v (w false)))
  rw [samples_bool μ (fun x z => quad F (pairVec (a.v x) (b.v z)))]
  refine μ.E_congr fun z _ => ?_
  rw [← a.ensemble.mean_test]
  exact μ.E_congr fun x _ => fixRight_quad _ _ _

end LogRank.TangentStates
