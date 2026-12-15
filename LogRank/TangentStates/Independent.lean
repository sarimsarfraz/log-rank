module
public import LogRank.TangentStates.Response

/-! Posterior bound after clipping with respect to a covariance. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

theorem reference_tail (a : Signal μ ι) {K D τ ε : ℝ} {N : ℕ} {W F Ω : Mat ι}
    (hk : 0 < K) (ht : 0 < τ) (he : 0 < ε)
    (hb : a.Balanced K) (hw : Clip Ω a.ensemble.state.A D W)
    (hf : Contractive F) (g : X → ι → ℝ)
    (ha : ∀ x, a.v x = direction (g x))
    (hu : ∀ x, 0 < μ x → 0 < g x ⬝ᵥ g x ∧ g x ⬝ᵥ g x ≤ 1)
    (A : X → Prop) (hs : 1/2 ≤ μ.prob A)
    (hy : ∀ x, 0 < μ x → A x → τ^2/4 ≤ (W *ᵥ g x) ⬝ᵥ (W *ᵥ g x))
    (hc : 2 * (D * (F * Ω).trace) + 2 * ((1 + log 2 - N * log ε)/K) < ε * (τ^2/4)) :
    (μ.condition A).prob (fun x => ε < quad F (direction (W *ᵥ g x))) ≤ ε^N := by
  by_contra! h
  let B := fun x => A x ∧ ε < quad F (direction (W *ᵥ g x))
  have hz : ε^N / 2 ≤ μ.prob B := tail_event he hs h
  have hp : 0 < μ.prob B := lt_of_lt_of_le (by positivity) hz
  let T := Wᵀ * F * W
  have hT : Contractive T := compress_effect hf (effect_norm hw.effect)
  have h₁ : ε * (τ^2/4) ≤ (μ.condition B).E (fun x => quad T (a.v x)) := by
    rw [← (μ.condition B).E_const (ε * (τ^2/4))]
    refine Law.E_mono _ ?_
    intro x hx
    obtain ⟨hx,hA,hB⟩ := (μ.condition_pos_iff _ hp _).mp hx
    obtain ⟨hg,hg'⟩ := hu x hx
    have h' := hy x hx hA
    rw [ha]
    exact direction_rare hg hg' hf.1 he h' (lt_of_lt_of_le (by positivity) h') hB
  have hW : (T * a.ensemble.state.A).trace ≤ D * (F * Ω).trace := by
    have hr := hw.other.pair hf.1
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm Ω] at hr
    change (Wᵀ * F * W * a.ensemble.state.A).trace ≤ _
    rw [symm_of_psd hw.effect.1,Matrix.mul_assoc _ W a.ensemble.state.A,
      trace_mul_comm (W * F),← Matrix.mul_assoc]
    exact hr
  refine hc.not_ge ((h₁.trans (a.onEvent_test hk hb hp hT)).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left hW (by norm_num))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (tail_log he hz) hk.le)
      (by norm_num))

end LogRank.TangentStates
