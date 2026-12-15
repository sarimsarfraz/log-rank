module
public import LogRank.CubePower.Restriction

/-! Selection of a law by finite minimization.

We only need to compare a law with its restrictions. Instead of
differentiating the entropy of a matrix, minimize over positive events
and split the chosen event into two children. This costs one nat. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}


namespace Signal
variable (a : Signal μ ι)

lemma H_congr {ν : Law X} (b : Signal ν ι) (h : μ = ν) (hv : a.v = b.v) : a.H = b.H := by
  subst ν
  cases a
  cases b
  cases hv
  rfl

def Balanced (K : ℝ) : Prop := ∀ A : X → Prop, 0 < μ.prob A →
  K * (a.H - (a.onEvent A).H) ≤ -log (μ.prob A)

theorem select {K : ℝ} (hk : 0 ≤ K) : ∃ A : X → Prop,
    0 < μ.prob A ∧ -log (μ.prob A) ≤ K * log (Fintype.card ι:ℝ) ∧
    (a.onEvent A).Balanced K := by
  let S : Finset (X → Prop) := univ.filter (fun A => 0 < μ.prob A)
  let V (A : X → Prop) := -log (μ.prob A) + K * (a.onEvent A).H
  have ht : (fun _ => True) ∈ S := by simp [S,event_full]
  obtain ⟨A,hA,hm⟩ := S.exists_min_image V ⟨_,ht⟩
  have hp := (mem_filter.mp hA).2
  refine ⟨A,hp,?_,?_⟩
  · have hv := hm _ ht
    simp only [V,event_full,log_one,neg_zero,zero_add] at hv
    exact (le_add_of_nonneg_right (mul_nonneg hk (a.onEvent A).H_nonneg)).trans
      (hv.trans (mul_le_mul_of_nonneg_left (a.onEvent _).H_le hk))
  intro B hB
  have hi : μ.prob (fun x => A x ∧ B x) = μ.prob A * (μ.condition A).prob B :=
    (event_prob μ A B).symm
  have hh := hm _ (mem_filter.mpr ⟨mem_univ _,hi.symm ▸ mul_pos hp hB⟩)
  have he := ((a.onEvent A).onEvent B).H_congr (a.onEvent (fun x => A x ∧ B x))
    (event_condition μ A B hp hB) rfl
  rw [he]
  unfold V at hh
  rw [hi,log_mul hp.ne' hB.ne'] at hh
  linarith

lemma balanced_drop {K : ℝ} (h : a.Balanced K) (A : X → Prop) :
    K * (μ.prob A * (a.H - (a.onEvent A).H)) ≤ μ.prob A * (-log (μ.prob A)) := by
  rcases (μ.prob_nn A).eq_or_lt with h₀|h₀
  · simp [← h₀]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h A h₀) h₀.le

lemma balanced_rel {K : ℝ} (hk : 0 ≤ K) (h : a.Balanced K)
    {A : X → Prop} (ha : 0 < μ.prob A) :
    K * (a.onEvent A).ensemble.state.rel a.ensemble.state ≤ 1 - log (μ.prob A) := by
  let B := fun x => ¬A x
  have ht : μ.prob A + μ.prob B = 1 := event_add μ A
  have hl : μ.prob B * (-log (μ.prob B)) ≤ μ.prob A := by
    rcases (μ.prob_nn B).eq_or_lt with he|he
    · rw [← he,zero_mul]; exact ha.le
    have hu := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos he) he.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ he.ne'] at hu
    linarith
  have hb := (a.balanced_drop h B).trans hl
  have hv := mul_nonneg hk (mul_nonneg (μ.prob_nn B)
    (State.rel_nonneg _ _ (a.event_abs B)))
  have he := congrArg (fun t => K * t) (a.rel_complement A)
  change K * (_ + μ.prob B * (a.onEvent B).ensemble.state.rel a.ensemble.state) =
    K * (a.H - _ - μ.prob B * (a.onEvent B).H) at he
  apply le_of_mul_le_mul_left _ ha
  linarith only [hv,hb,he,a.balanced_drop h A,congrArg (fun t => K * t * a.H) ht]

theorem onEvent_test {K : ℝ} (hk : 0 < K) (h : a.Balanced K)
    {A : X → Prop} (ha : 0 < μ.prob A) {F : Mat ι} (hf : Contractive F) :
    (μ.condition A).E (fun x => quad F (a.v x)) ≤
      2 * (F * a.ensemble.state.A).trace + 2 * ((1 - log (μ.prob A))/K) := by
  have ht := effect_bound (a.event_abs A) hf
  rw [← Ensemble.mean_test] at ht
  refine ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [le_div_iff₀ hk,mul_comm]
  exact a.balanced_rel hk.le h ha

end Signal
end LogRank.CubePower
