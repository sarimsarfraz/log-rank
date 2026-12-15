module

public import LogRank.GroupFusion.Atoms

/-! Retain visible inputs where both the completion probability and
one atom of successful tests have fixed positive mass. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

open Parent Fusion

variable {A I U X Y M : Type} [Fintype A] [AddCommMonoid M] {key : A → M}
  [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p : A → ℝ} {Q : A → A → A → A → ℝ}
  {W : (I → A) → A → A → ℝ} {cost : A → A → ℝ}
  {E : (I → A) → Prop} {g h : (I → A) → A}
  {C τ ε t β : ℝ} {N R : ℕ} (B : Batch A I U X Y)

def selected (p : A → ℝ) (E : (I → A) → Prop)
    (W : (I → A) → A → A → ℝ) (t β : ℝ) (z : I → A) : Prop :=
  E z ∧ Heavy (W z) t ∧ β ≤ B.share p z

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
lemma heavy_share (hp : IsLaw p) (E : (I → A) → Prop)
    (W : (I → A) → A → A → ℝ) (t : ℝ) (hβ : 0 ≤ β) (z : I → A) :
    B.share p z * mark (E z ∧ Heavy (W z) t) ≤ β + mark (selected B p E W t β z) := by
  by_cases he : E z ∧ Heavy (W z) t
  · rw [mark_true he, mul_one]
    by_cases hs : β ≤ B.share p z
    · rw [mark_true (show selected B p E W t β z from ⟨he.1, he.2, hs⟩)]
      exact (B.share_range hp z).2.trans (le_add_of_nonneg_left hβ)
    exact (le_of_not_ge hs).trans (le_add_of_nonneg_right (mark_nonneg _))
  rw [mark_false he, mul_zero]
  exact add_nonneg hβ (mark_nonneg _)

omit [DecidableEq I] in
lemma local_budget (hp : IsLaw p) (hq : KeySwap key p Q)
    (hw : KeyRetention p E g h Q W cost τ ε) (hs : Sound key B E g h)
    (hβ : 0 ≤ β) (ht : 0 ≤ t) (L K : M → Finset A)
    (hL : ∀ a, (L a).card ≤ R) (hK : ∀ a, (K a).card ≤ R) (z : I → A) :
    τ * B.share p z ≤
      avg (iid p) (fun u => mark (B.ok z u) *
        penalty key Q cost B.i B.j L K (B.first z u) (B.second z u)) +
      (R : ℝ) ^ 2 * t + (β + mark (selected B p E W t β z)) := by
  let G := fun u => mark (B.ok z u) *
    penalty key Q cost B.i B.j L K (B.first z u) (B.second z u)
  calc
    _ ≤ avg (iid p) (fun u => G u + (R : ℝ) ^ 2 * t +
        mark (B.ok z u) * mark (E z ∧ Heavy (W z) t)) := by
      rw [Batch.share, ← avg_smul]
      apply avg_mono (law_iid hp)
      intro u
      unfold G
      by_cases hok : B.ok z u
      · obtain ⟨hz, hx, hy, _⟩ := hs _ _ hok
        rw [mark_true hok, one_mul, one_mul, mul_one, mark_and, mark_true hz, one_mul]
        exact atom_budget hq hw ht _ _ L K hL hK _ _ z hz hx hy
      · simp only [mark_false hok, zero_mul, mul_zero, zero_add, add_zero]
        exact mul_nonneg (sq_nonneg _) ht
    _ ≤ _ := by
      rw [avg_add, avg_add, avg_const (law_iid hp), avg_mul]
      exact add_le_add le_rfl (heavy_share B hp E W t hβ z)

/-- The same `β` lower bounds the mass of the new event and the
completion probability on each of its visible inputs. -/
lemma selected_mass (hp : IsLaw p) (hq : KeySwap key p Q)
    (hw : KeyRetention p E g h Q W cost τ ε) (hs : Sound key B E g h)
    (hC : 0 ≤ C) (hb : B.Bounded p C)
    (hN : Fintype.card X + Fintype.card Y = N) (hl : KeyLists key p N R ε)
    (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hbudget : C * (3 * ε) + (R : ℝ) ^ 2 * t + 2 * β ≤ τ * avg (iid p) (B.share p)) :
    β ≤ mass p (selected B p E W t β) := by
  obtain ⟨L, K, hL, hK, hmiss⟩ := lists_for_pair hl hN B.i B.j
  have hpen := (hb _ (penalty_nn hq hw B.i B.j L K)).trans
    (mul_le_mul_of_nonneg_left (penalty_bound hp hq hw B.i B.j L K hmiss) hC)
  have ht' := avg_mono (law_iid hp) (local_budget B hp hq hw hs hβ ht L K hL hK)
  simp only [avg_add, avg_smul, avg_const (law_iid hp)] at ht'
  rw [mass_avg]
  linarith only [ht', hbudget, hpen]

end LogRank.GroupFusion
