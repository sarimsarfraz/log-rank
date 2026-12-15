module

public import LogRank.GroupFusion.Phase

/-! Linear contractions commute with the conditional mean. This converts
a matrix cancellation estimate into an integrated phase-change bound. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

open Parent Fusion TensorTest

variable {A J : Type} [Fintype A] [Fintype J] {q : A → ℝ}
  {α u ρ : ℝ} {P : Probe J}

/-- Entrywise conditional mean of tensors in any one choice of basis. -/
def tensorMean (q : A → ℝ) (T : A → J → ℂ) (j : J) : ℂ :=
  mean q (fun a => T a j)

lemma mean_contract (q : A → ℝ) (T : A → J → ℂ) (g : J → ℝ) :
    mean q (fun a => contract g (T a)) = contract g (tensorMean q T) := by
  simp only [mean, contract, tensorMean, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

lemma tensor_small (hp : Good P (u ^ 2) (α / 8))
    {v : J → ℂ} (hv : energy v = 1) :
    avg P.p (fun ω => mark (‖contract (P.g ω) v‖ ≤ u)) ≤ α / 8 := by
  have h := hp.small ℂ v (by rw [hv]; exact zero_lt_one)
  rw [hv, mul_one] at h
  refine (avg_mono P.law ?_).trans h
  intro ω
  exact mark_mono fun h => pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The test space may include auxiliary randomness, as long as the
contractions satisfy the uniform moment and small-ball estimates. -/
theorem tensor_phase_change (hp : Good P (u ^ 2) (α / 8))
    (hq : IsLaw q) (hα : 0 < α) (hu : 0 < u)
    (H : P.Ω → Prop) (x : P.Ω → ℂ) (T : A → J → ℂ)
    (hh : α ≤ avg P.p (fun ω => mark (H ω))) (hx : ∀ ω, H ω → x ω ≠ 0)
    (hv : ∀ a, q a ≠ 0 → energy (T a) = 1)
    (hm : energy (tensorMean q T) ≤ ρ) :
    (u * α / 8) ^ 2 ≤ ρ + avg q (fun a => avg P.p (fun ω =>
      mark (H ω ∧ Changed (x ω) (contract (P.g ω) (T a))))) := by
  apply phase_change P.law hq hα hu H x (fun a ω => contract (P.g ω) (T a)) hh hx
  · exact fun a ha => tensor_small hp (hv a ha)
  · intro a ha
    simpa only [hv a ha, one_mul] using hp.bounded ℂ (T a)
  · simp only [mean_contract]
    exact (hp.bounded ℂ (tensorMean q T)).trans ((one_mul _).le.trans hm)

end LogRank.GroupFusion
