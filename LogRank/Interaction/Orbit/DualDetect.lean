module
public import LogRank.Interaction.Orbit.Annihilator
public import LogRank.Interaction.Orbit.CrossDetect

/-! Simultaneous detection by agreement on a stable subgroup. -/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {Q N : Type} [Group Q] [Fintype Q] [AddCommGroup N] [Fintype N]
    (ρ : Q →* AddMonoid.End N) {m d R : ℝ} {X Z : Finset (AddChar N ℂ)}

/-- One subgroup of the original label domain works for every possible
transport witness obeying the stated surprise bound. -/
theorem dual_detector (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 1 ≤ R)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∃ g, dualAction ρ g x = y)
    (hZ : ∀ z ∈ Z, ∀ y ∈ Z, ∃ g, dualAction ρ g z = y)
    (hz : ∀ g z, z ∈ Z → dualAction ρ g z ∈ Z) (hcard : (Z.card:ℝ) ≤ d)
    (hxord : ∀ x ∈ X, (addOrderOf x:ℝ) ≤ R)
    (hzord : ∀ z ∈ Z, (addOrderOf z:ℝ) ≤ R) :
    ∃ A : AddSubgroup N, Stable ρ A ∧ log (A.index:ℝ) ≤ detectorBudget m d R ∧
      ∀ x ∈ X, ∀ z ∈ Z, ∀ P T : Law (AddChar N ℂ),
        (∀ v, 0 < P v → -log (P v) ≤ m) →
        (∀ v, 0 < T v → -log (T v) ≤ m) →
        Transport (dualAction ρ) P T x z → ∀ n ∈ A, z n = x n := by
  obtain ⟨H,hs,hv,hu⟩ :=
    transport_detector (dualAction ρ) hm hd hr hX hZ hz hcard hxord hzord
  refine ⟨annihilator H,annihilator_stable H hs,by rw [annihilator_index]; exact hv,?_⟩
  intro x hx z hz P T hP hT ht n hn
  have hh := (mem_annihilator H n).mp hn (z-x) (hu x hx z hz P T hP hT ht)
  rw [AddChar.sub_apply,AddChar.map_neg_eq_inv,← div_eq_mul_inv,div_eq_one_iff_eq (x.val_isUnit n).ne_zero] at hh
  exact hh

end LogRank.Interaction
