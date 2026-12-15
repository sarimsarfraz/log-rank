module

public import LogRank.MarkedPoly.Reweight

/-!
# Comparing a predicted product with a common joint test

The observed tag and joint test remain fixed when resampling the
two labels at their sum. Thus the average discrepancy against
the conditional pair law equals the discrepancy on the observed
pair itself. No deterministic choice of a joint test from the
marked union is required.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {A M Ω B Δ : Type} [Fintype A] [AddCommMonoid A] [Fintype M] [Fintype Ω]
  [Fintype Δ] [Nonempty Δ]

namespace Scheme

variable (S : Scheme A M Ω B Δ) {D : ℕ} {L : ℝ}

def discrepancy (t : Tag M) (J : A × A → Δ → ℂ) (l : A × A) : ℝ :=
  if l ∈ S.book (total l) then energy (S.signal t l - J l) else 0

def error (x : Ω) := S.discrepancy (S.tag x) (S.joint x) (labels (S.record x))

omit [AddCommMonoid A] [Fintype Δ] [Nonempty Δ] in
theorem signal_success {x : Ω} (hx : S.success x) :
    S.signal (S.tag x) (labels (S.record x)) = S.joint x (labels (S.record x)) := by
  rw [signal,ite_eq_left (S.predicts_iff.mpr
    ⟨hx.1,by rw [hx.2.1,hx.2.2.1],hx.2.1.symm,rfl⟩).1,hx.2.2.1,hx.2.2.2]

variable {S} (h : S.Estimates D L)
include h

theorem signal_bound (t : Tag M) (l : A × A) : energy (S.signal t l) ≤ (4:ℝ)^D := by
  unfold signal
  split
  · next hm => exact h.prod _ hm.1
  rw [(energy_zero_iff _).mpr rfl]; positivity

theorem error_bound : S.ν.E S.error ≤ 2 * (4^D+1) * exp (-20*(D:ℝ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.failure (by positivity : 0 ≤ 2*((4:ℝ)^D+1)))
  rw [prob_E,← E_mul_left]
  refine E_mono _ fun x hx => ?_
  by_cases hs : S.success x
  · rw [ite_eq_right (not_not.mpr hs),mul_zero,error,discrepancy,S.signal_success hs,sub_self,
      (energy_zero_iff _).mpr rfl,ite_self]
  rw [ite_eq_left hs,mul_one,error,discrepancy]
  split
  · next hl =>
      refine (energy_diff _ _).trans ?_
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left (signal_bound h _ _) zero_le_two)
        (mul_le_mul_of_nonneg_left (h.joint_unit x hx _ hl) zero_le_two)
  positivity

theorem discrepancy_sum (x : Ω) :
    (∑ l ∈ S.book (S.score x), energy
      ((√(weight S.μ l):ℂ) • S.signal (S.tag x) l - (√(weight S.μ l):ℂ) • S.joint x l)) =
      ∑ l with total l = S.score x, weight S.μ l * S.discrepancy (S.tag x) (S.joint x) l := by
  have hsub : S.book (S.score x) ⊆ univ.filter fun l => total l = S.score x :=
    fun _ hl => mem_filter.mpr ⟨mem_univ _,h.same _ _ hl⟩
  refine Eq.trans ?_ (sum_subset hsub ?_)
  · refine sum_congr rfl fun l hl => ?_
    rw [← smul_sub,energy_root (weight_nonneg _ _),discrepancy,h.same _ _ hl,ite_eq_left hl]
  intro l hl hn
  rw [discrepancy,(mem_filter.mp hl).2,ite_eq_right hn,mul_zero]

theorem proxy_step (x : Ω) :
    S.proxy x ≤ 2 * S.target x + 2 * exp (D:ℝ) *
      ∑ l with total l = S.score x, weight S.μ l * S.discrepancy (S.tag x) (S.joint x) l := by
  unfold proxy spectral target
  refine (energy_compare _ _).trans (add_le_add le_rfl ?_)
  rw [← sum_sub_distrib,← discrepancy_sum h x,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((energy_sum _ _).trans ?_) zero_le_two
  exact mul_le_mul_of_nonneg_right (h.short _) (sum_nonneg fun _ _ => energy_nonneg _)

theorem proxy_upper :
    S.ν.E S.proxy ≤ 2 * exp (-20*(D:ℝ)) +
      2 * exp (D:ℝ) * (2 * (4^D+1) * exp (-20*(D:ℝ))) := by
  refine (S.ν.E_mono (fun x _ => proxy_step h x)).trans ?_
  rw [E_add,E_mul_left,E_mul_left,← h.resample (fun _ => S.discrepancy)]
  exact add_le_add (mul_le_mul_of_nonneg_left h.cancellation zero_le_two)
    (mul_le_mul_of_nonneg_left (error_bound h) (by positivity))

end Scheme

end LogRank.MarkedPoly
