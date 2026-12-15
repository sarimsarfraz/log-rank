module
public import LogRank.CubePower.Common
public import LogRank.CubePower.Balance

/-! Independent-label tail bounds from a balanced law. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}


lemma tail_log {t ε : ℝ} {N : ℕ} (he : 0 < ε) (hh : ε^N / 2 ≤ t) :
    1 - log t ≤ 1 + log 2 - N * log ε := by
  have h := log_le_log (by positivity : 0 < ε^N/2) hh
  rw [log_div (by positivity) (by norm_num),log_pow] at h
  linarith

lemma tail_event {A B : X → Prop} {ε : ℝ} {N : ℕ} (he : 0 < ε)
    (ha : 1/2 ≤ μ.prob A) (hb : ε^N < (μ.condition A).prob B) :
    ε^N / 2 ≤ μ.prob (fun x => A x ∧ B x) := by
  rw [← event_prob,div_eq_inv_mul,← one_div]
  exact mul_le_mul ha hb.le (by positivity) (μ.prob_nn _)

theorem independent_tail (a : Signal μ ι) {K D τ ε : ℝ} {N : ℕ} {W F : Mat ι}
    (hk : 0 < K) (ht : 0 < τ) (he : 0 < ε)
    (hb : a.Balanced K) (hw : Cut a.ensemble.state.A D W)
    (hf : Contractive F) (g : X → ι → ℝ)
    (ha : ∀ x, a.v x = direction (g x))
    (hu : ∀ x, 0 < μ x → 0 < g x ⬝ᵥ g x ∧ g x ⬝ᵥ g x ≤ 1)
    (A : X → Prop) (hs : 1/2 ≤ μ.prob A)
    (hy : ∀ x, 0 < μ x → A x → τ^2/4 ≤ ((1-W) *ᵥ g x) ⬝ᵥ ((1-W) *ᵥ g x))
    (hc : 2 * (D * F.trace) + 2 * ((1 + log 2 - N * log ε)/K) < ε * (τ^2/4)) :
    (μ.condition A).prob (fun x => ε < quad F (direction ((1-W) *ᵥ g x))) ≤ ε^N := by
  by_contra! h
  let B := fun x => A x ∧ ε < quad F (direction ((1-W) *ᵥ g x))
  have hz : ε^N / 2 ≤ μ.prob B := tail_event he hs h
  have hp : 0 < μ.prob B := lt_of_lt_of_le (by positivity) hz
  let T := (1-W)ᵀ * F * (1-W)
  have hT : Contractive T := compress_effect hf (effect_norm hw.effect_low)
  have h₁ : ε * (τ^2/4) ≤ (μ.condition B).E (fun x => quad T (a.v x)) := by
    rw [← (μ.condition B).E_const (ε * (τ^2/4))]
    refine Law.E_mono _ ?_
    intro x hx
    obtain ⟨hx,hA,hB⟩ := (μ.condition_pos_iff _ hp _).mp hx
    obtain ⟨hg,hg'⟩ := hu x hx
    have h' := hy x hx hA
    rw [ha]
    exact direction_rare hg hg' hf.1 he h' (lt_of_lt_of_le (by positivity) h') hB
  refine hc.not_ge ((h₁.trans (a.onEvent_test hk hb hp hT)).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left (hw.pair_low hf.1) (by norm_num))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (tail_log he hz) hk.le)
      (by norm_num))

end LogRank.CubePower
