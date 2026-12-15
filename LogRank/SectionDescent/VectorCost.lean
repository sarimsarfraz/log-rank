module

public import LogRank.SectionDescent.Parameters
public import LogRank.ComponentVector.Vector

/-!
# Stabilizer costs for supported irreducibles
-/

@[expose] public section
noncomputable section
namespace LogRank.SectionDescent
open GroupEntropy GroupEntropy.Table GroupBranch Solvable.High Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  {r : ℕ} {K B : ℝ}

namespace Scale

open Solvable Interaction.Solvable Nilpotent

/-- Charge each vector stabilizer to K^18 bits. All logarithms in this calculation
are natural until the final division by log 2. -/
lemma vector_cost (h : Scale r K) :
    (log (r:ℝ) + Sections.cost (log ((2*r^2:ℕ):ℝ)) (K^7) (4 * log (r:ℝ)) r) /
      log 2 ≤ K^18 := by
  let D := log ((2*r^2:ℕ):ℝ)
  let T := D * (1 + 4 * log (r:ℝ)) + 4 * log (r:ℝ) * (D + K^7)
  have hp := h.pos
  have hD : 0 ≤ D := log_natCast_nonneg _
  have hr := log_natCast_nonneg r
  have hT : 0 ≤ T := by unfold T; positivity
  have h₁ : 1 + log (r:ℝ) ≤ K := (add_le_add le_rfl (log_rank_mono r)).trans h.le
  have h₂ : D ≤ 2 * K := (log_rank_order r).trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have h₃ : D + K^7 ≤ 3 * K^7 := by linarith only [h₂, h.self_pow (by decide : 1 ≤ 7)]
  have h₄ : T ≤ 20 * K^8 := by
    have h₅ : 1 + 4 * log (r:ℝ) ≤ 4 * K := by linarith only [h₁]
    have h₆ : 4 * log (r:ℝ) ≤ 4 * K := by linarith only [h₁]
    unfold T
    linarith only [mul_le_mul h₂ h₅ (by positivity) (by positivity),
      mul_le_mul h₆ h₃ (by positivity) (by positivity), h.pow_mono (by decide : 2 ≤ 8)]
  have hb : log (r:ℝ) + (T + 2 * T^2) ≤ 821 * K^16 := by
    linarith only [h₁, h₄, pow_le_pow_left₀ hT h₄ 2,
      h.self_pow (by decide : 1 ≤ 16), h.pow_mono (by decide : 8 ≤ 16)]
  apply (div_le_iff₀ (by linarith only [GroupEntropy.half_le_log_two] : 0 < log 2)).mpr
  refine hb.trans ?_
  have hu : (1642:ℝ) ≤ K^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) h.large 2]
  linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hp.le 16),
    mul_le_mul_of_nonneg_left GroupEntropy.half_le_log_two (pow_nonneg hp.le 18)]

theorem vector (h : Scale r K) (hs : Sections.Small G (K^7))
    (P : Table G A) (f : G → Bool) (hr : (productMatrix f).rank ≤ r)
    (a : A) (ha : a ∈ P.active (value f)) :
    ∃ v : Fin (P.dim a) → ℂ, ‖WithLp.toLp 2 v‖ = 1 ∧
      ∀ x : G, bits (fixer (P.rep a) (act (P.rep a) x v)).index ≤ K^18 := by
  have hd := ((single_le_sum (fun i _ => Nat.zero_le (P.dim i)) ha).trans
    (P.degree_le_real_rank f)).trans hr
  let : Nonempty (Fin (P.dim a)) := ⟨⟨0,P.pos a⟩⟩
  obtain ⟨v,hv,hc⟩ := ComponentVector.small_unit_vector (P.rep a) (2*r^2)
    hs (h.one_pow 7) fun g c v hv he =>
      (P.eigen_order f a ha g c v hv he).2.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))
  rw [Fintype.card_fin] at hc
  refine ⟨v, hv, fun x => le_trans ?_ h.vector_cost⟩
  exact div_le_div_of_nonneg_right
    (((log_mono_nat Subgroup.index_pos (fixer_index _ _ x)).trans hc).trans
      (ComponentVector.cost_mono _ (h.one_pow 7) (P.pos a) hd)) (log_nonneg (by norm_num))

end Scale

end LogRank.SectionDescent
