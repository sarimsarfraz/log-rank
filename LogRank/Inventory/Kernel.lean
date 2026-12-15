module

public import LogRank.Inventory.Escape
public import LogRank.GroupFusion.Reference
public import LogRank.Entropy.Law

/-!
# Resample the ordered pair given its sum

The kernel is the ordinary product law restricted to the current sum
fiber and normalized there. Rows of positive reference weight are
probability laws. On nonzero sums the phase mean vanishes by the
convolution-square hypothesis.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Inventory

open GroupFusion Entropy

variable {A : Type} [Fintype A] [AddCommGroup A] {p : Law A} {σ : A → ℂ}

def resample (p : Law A) (x y : A × A) : ℝ :=
  reference id p (fun _ _ => True) x.1 x.2 y.1 y.2

def Cancel (p : Law A) (σ : A → ℂ) : Prop :=
  ∀ s ≠ 0, convSq (fun a => (p a : ℂ) * σ a) s = 0

theorem resample_law {x : A × A} (ha : 0 < p x.1) (hb : 0 < p x.2) :
    IsLaw (resample p x) :=
  reference_law id (fun _ _ => True) p.isLaw trivial ha hb

theorem resample_nn (p : Law A) (x y : A × A) : 0 ≤ resample p x y :=
  (reference_swap id (fun _ _ => True) p.isLaw).nonneg _ _ _ _

theorem resample_sum {x y : A × A} (h : resample p x y ≠ 0) : x.1 + x.2 = y.1 + y.2 :=
  (reference_support id (fun _ _ => True) h).2.2

theorem resample_balance (p : Law A) (x y : A × A) :
    p x.1 * p x.2 * resample p x y = p y.1 * p y.2 * resample p y x :=
  reference_balance id (fun _ _ => True) p _ _ _ _

theorem resample_output (p : Law A) (y : A × A) :
    ∑ x, p x.1 * p x.2 * resample p x y ≤ p y.1 * p y.2 := by
  rw [Fintype.sum_prod_type]
  exact (reference_swap id (fun _ _ => True) p.isLaw).output _ _

theorem resample_le (p : Law A) (x y : A × A) :
    p x.1 * p x.2 * resample p x y ≤ p y.1 * p y.2 :=
  (single_le_sum (fun x _ => mul_nonneg (mul_nonneg (p.nn x.1) (p.nn x.2))
    (resample_nn p x y)) (mem_univ x)).trans (resample_output p y)

lemma fiber_phase (p : Law A) (σ : A → ℂ) (s : A) :
    (∑ y : A × A, fiberWeight id p (fun _ _ => True) s y.1 y.2 • phases σ y) =
      convSq (fun a => (p a : ℂ) * σ a) s := by
  rw [Fintype.sum_prod_type, convSq]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (s - a)]
  · simp only [phases, fiberWeight, id_eq, add_sub_cancel, and_self, ↓reduceIte,
      Complex.real_smul, Complex.ofReal_mul]
    ring
  · intro b _ hb
    have h : a + b ≠ s := fun he => hb (by rw [← he, add_sub_cancel_left])
    simp [fiberWeight, h]
  simp

theorem resample_zero (hc : Cancel p σ) {x : A × A} (hx : x.1 + x.2 ≠ 0) :
    (∑ y, resample p x y • phases σ y) = 0 := by
  let m := fiberMass id p (fun _ _ => True) (x.1 + x.2)
  calc
    _ = m⁻¹ • ∑ y : A × A,
          fiberWeight id p (fun _ _ => True) (x.1 + x.2) y.1 y.2 • phases σ y := by
      rw [smul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [resample, reference, ↓reduceIte, id_eq, div_eq_mul_inv, m, ← mul_smul,
        mul_comm]
    _ = _ := by rw [fiber_phase, hc _ hx, smul_zero]

end LogRank.Inventory
