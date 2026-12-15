module

public import LogRank.SwapSpec
public import Mathlib.Data.ZMod.Basic

/-!
# Fourth moment of a squarefree polynomial, by finite Parseval

We use the coefficient version of testing at independent uniform
fourth roots of unity. Squaring adds exponent vectors in `ZMod 4`.
The fourth moment is both the sum of squared norms of coefficients
of the square and the sum of squared norms of autocorrelations. The
identity follows by reindexing four finite sums. The autocorrelation
at zero alone gives the desired lower bound.
-/

@[expose] public section
noncomputable section
open scoped Classical ComplexConjugate
open Finset

namespace LogRank.Inventory

variable {A Γ : Type} [Fintype Γ] [DecidableEq Γ]

def fibersEnergy (s : Finset A) (k : A → Γ) (v : A → ℂ) : ℝ :=
  ∑ z, ‖∑ a ∈ s with k a = z, v a‖ ^ 2

lemma fibersEnergy_expand (s : Finset A) (k : A → Γ) (v : A → ℂ) :
    (fibersEnergy s k v : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s, if k b = k a then v a * conj (v b) else 0 := by
  rw [fibersEnergy, Complex.ofReal_sum, ← sum_fiberwise s k]
  refine sum_congr rfl fun z _ => ?_
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum, sum_filter, (mem_filter.mp ha).2]

variable [AddCommGroup Γ]

lemma autocorrelation_identity (s : Finset A) (k : A → Γ) (v : A → ℂ) :
    fibersEnergy (s ×ˢ s) (fun p => k p.1 + k p.2) (fun p => v p.1 * v p.2) =
    fibersEnergy (s ×ˢ s) (fun p => k p.1 - k p.2) (fun p => v p.1 * conj (v p.2)) := by
  apply Complex.ofReal_inj.mp
  rw [fibersEnergy_expand, fibersEnergy_expand]
  simp only [sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun b _ => ?_
  have he : k d - k b = k a - k c ↔ k c + k d = k a + k b := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm (k d) (k c)]
  simp only [he, map_mul, starRingEnd_self_apply]
  split <;> ring

theorem fourth_moment (s : Finset A) (k : A → Γ) (hk : Function.Injective k) (v : A → ℂ) :
    (∑ a ∈ s, ‖v a‖ ^ 2) ^ 2 ≤
      ∑ z, ‖∑ p ∈ s ×ˢ s with k p.1 + k p.2 = z, v p.1 * v p.2‖ ^ 2 := by
  change _ ≤ fibersEnergy _ _ _
  rw [autocorrelation_identity, fibersEnergy]
  refine le_trans ?_ (single_le_sum (fun z _ => sq_nonneg _) (mem_univ (0 : Γ)))
  have hx : (∑ p ∈ s ×ˢ s with k p.1 - k p.2 = 0, v p.1 * conj (v p.2)) =
      ((∑ a ∈ s, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_filter, sum_product, Complex.ofReal_sum]
    refine sum_congr rfl fun a ha => ?_
    simp only [sub_eq_zero, hk.eq_iff, sum_ite_eq, ha, ↓reduceIte,
      Complex.mul_conj, Complex.sq_norm]
  rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end LogRank.Inventory
