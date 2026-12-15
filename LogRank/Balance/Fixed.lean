module
public import LogRank.Balance.Critical

/-!
# Existence of an exact balancing law

A lower bound on the averaged field on the original law suffices
to obtain the prescribed fixed point on the whole active alphabet.
-/
@[expose] public section
noncomputable section
namespace LogRank.Balance
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M]

variable {p μ : Law M} {L : ℝ} {N : ℕ}

/-- Same support and a one-sided density cap. -/
def Close (p μ : Law M) (L : ℝ) : Prop :=
  (∀ x, 0 < μ x ↔ 0 < p x) ∧ ∀ x, μ x ≤ exp L * p x

omit [AddCommMonoid M] in
theorem Close.blended (hL : 0 ≤ L) (h : Close p μ L) : Close p (blend p μ) L := by
  refine ⟨fun x => ⟨fun hx => ?_,fun hx => by
    rw [blend_apply]; linarith [μ.nn x]⟩,fun x => ?_⟩
  · by_contra! hn
    have hy := le_of_not_gt (mt (h.1 x).mp (not_lt.mpr hn))
    rw [blend_apply] at hx
    linarith
  · rw [blend_apply]
    linarith only [h.2 x,le_mul_of_one_le_left (p.nn x) (one_le_exp_iff.mpr hL)]

theorem normalize (h : Close p μ L) {s : ℝ}
    (he : ∀ x, 0 < p x → score p μ N x = s) (x : M) :
    μ x = p x ^ 2 * exp (field (blend p μ) N x) / exp s := by
  rcases (p.nn x).eq_or_lt with hx|hx
  · have hμ := le_antisymm (h.2 x) (by rw [← hx,mul_zero]; exact μ.nn x)
    rw [hμ,← hx]
    simp
  have hu := he x hx
  rw [score] at hu
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr ((h.1 x).mpr hx)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_div (by positivity) (exp_pos _).ne',
    log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp, log_exp]
  push_cast
  linarith only [hu]

theorem fixed (p : Law M) (hn : 0 < N) (hL : 4 ≤ L)
    (hb : ∀ μ : Law M, Close p (blend p μ) L →
      p.H - L/2 ≤ p.E (field (blend p μ) N)) :
    ∃ (μ : Law M) (Z : ℝ), Close p μ L ∧ exp (-L/2) ≤ Z ∧
      ∀ x, μ x = p x ^ 2 * exp (field (blend p μ) N x) / Z := by
  have hl : 0 ≤ L := by linarith
  obtain ⟨μ,h,hm⟩ := maximizer p N hl
  have hc : Close p μ L := ⟨box_pos h,h.1.2⟩
  obtain ⟨s,hs,he⟩ := equal_scores hn hL h hm (hb μ (hc.blended hl))
  exact ⟨μ,exp s,hc,exp_le_exp.mpr hs,normalize hc he⟩

end LogRank.Balance
