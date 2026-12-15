module

public import LogRank.GroupFusion.PhaseTensor
public import LogRank.GroupFusion.Spec

/-! Build the retained kernel used in fusion from transportation of
unit tensors, small conditional means, and a retained event of tests
on each visible input. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

open Parent Fusion TensorTest

/-- Tests and tensor coordinates for one row of the reference kernel.
The tensor for a proposal only needs to have norm one on the support
of this row. -/
structure Ready {B J : Type} [Fintype B] [Fintype J] (q : B → ℝ)
    (P : Probe J) (H : P.Ω → Prop) (x : P.Ω → ℂ) (T : B → J → ℂ) (α u ρ : ℝ) : Prop where
  law : IsLaw q
  tests : Good P (u ^ 2) (α / 8)
  mass : α ≤ avg P.p (fun ω => mark (H ω))
  incoming : ∀ ω, H ω → x ω ≠ 0
  unit : ∀ b, q b ≠ 0 → energy (T b) = 1
  cancellation : energy (tensorMean q T) ≤ ρ

variable {A M I : Type} [Fintype A] [AddCommMonoid M] {key : A → M}
  {p : A → ℝ} {Q : A → A → A → A → ℝ} {E : (I → A) → Prop}
  {valid : A → A → Prop} {g h : (I → A) → A} {ρ : A → A → ℝ}
  {α u ε t : ℝ}

/-- Invalid inputs are charged the entire required success probability.
For valid inputs the charge is the squared norm of the conditional mean,
or an upper bound on this quantity. -/
def rowCost (valid : A → A → Prop) (ρ : A → A → ℝ) (τ : ℝ) (a b : A) : ℝ :=
  if valid a b then ρ a b else τ

lemma atom_le_one (hq : KeySwap key p Q) (a b u v : A) : Q a b u v ≤ 1 := by
  calc
    _ ≤ ∑ y, Q a b u y := single_le_sum (fun y _ => hq.nonneg a b u y) (mem_univ v)
    _ ≤ ∑ x, ∑ y, Q a b x y :=
      single_le_sum (fun x _ => sum_nonneg fun y _ => hq.nonneg a b x y) (mem_univ u)
    _ ≤ _ := hq.row a b

variable {J : (I → A) → Type} [∀ z, Fintype (J z)]
  (P : ∀ z, Probe (J z)) (H : ∀ z, (P z).Ω → Prop)
  (x : ∀ z, (P z).Ω → ℂ) (T : ∀ z, (A × A) → J z → ℂ)

/-- Joint test event for the proposed new pair. -/
def phaseEvent (z : I → A) (a b : A) (ω : (P z).Ω) : Prop :=
  H z ω ∧ Changed (x z ω) (contract ((P z).g ω) (T z (a, b)))

def phaseWeight (valid : A → A → Prop) (Q : A → A → A → A → ℝ)
    (g h : (I → A) → A) (z : I → A) (a b : A) : ℝ :=
  if valid (g z) (h z) then
    Q (g z) (h z) a b * avg (P z).p (fun ω => mark (phaseEvent P H x T z a b ω))
  else 0

theorem phase_retention (hq : KeySwap key p Q) (hα : 0 < α) (hu : 0 < u)
    (hρ : ∀ a b, 0 ≤ ρ a b)
    (hc : (∑ a, ∑ b, p a * p b * rowCost valid ρ ((u * α / 8) ^ 2) a b) ≤ ε)
    (hr : ∀ z, E z → valid (g z) (h z) →
      Ready (joint (Q (g z) (h z))) (P z) (H z) (x z) (T z) α u (ρ (g z) (h z))) :
    KeyRetention p E g h Q (phaseWeight P H x T valid Q g h)
      (rowCost valid ρ ((u * α / 8) ^ 2)) ((u * α / 8) ^ 2) ε := by
  refine ⟨?_, ?_, ?_, ?_, hc⟩
  · intro z _ a b
    unfold phaseWeight
    split
    · exact mul_nonneg (hq.nonneg _ _ _ _)
        (avg_nonneg (P z).law fun _ => mark_nonneg _)
    exact le_rfl
  · intro z _ a b
    unfold phaseWeight
    split
    · exact mul_le_of_le_one_right (hq.nonneg _ _ _ _) (avg_mark_le_one (P z).law _)
    exact hq.nonneg _ _ _ _
  · intro z hz
    by_cases hv : valid (g z) (h z)
    · have h := hr z hz hv
      have ht := tensor_phase_change h.tests h.law hα hu _ _ _ h.mass h.incoming h.unit h.cancellation
      simpa only [phaseWeight, rowCost, ite_eq_left hv, phaseEvent, avg, Fintype.sum_prod_type,
        joint] using ht
    simp [phaseWeight, rowCost, hv]
  intro a b
  unfold rowCost
  split
  · exact hρ _ _
  exact sq_nonneg _

/-- A heavy atom certifies a new event of test mass at least `t`
and a valid incoming pair. In particular it keeps all previous tests. -/
theorem phase_retained (hq : KeySwap key p Q) (ht : 0 < t)
    {z : I → A} {a b : A} (hw : t ≤ phaseWeight P H x T valid Q g h z a b) :
    valid (g z) (h z) ∧ t ≤ Q (g z) (h z) a b ∧
      t ≤ avg (P z).p (fun ω => mark (phaseEvent P H x T z a b ω)) := by
  by_cases hv : valid (g z) (h z)
  · rw [phaseWeight, ite_eq_left hv] at hw
    exact ⟨hv, hw.trans (mul_le_of_le_one_right (hq.nonneg _ _ _ _) (avg_mark_le_one (P z).law _)),
      hw.trans (mul_le_of_le_one_left (avg_nonneg (P z).law fun _ => mark_nonneg _)
        (atom_le_one hq _ _ _ _))⟩
  rw [phaseWeight, ite_eq_right hv] at hw
  exact (ht.not_ge hw).elim

end LogRank.GroupFusion
