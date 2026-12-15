module

public import LogRank.Fusion.Atoms

/-! Discard visible inputs with low completion probability or no large
swap atom. The cap and the list bound control how much mass is lost. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Fusion

open Parent

variable {A I U X Y : Type} [Fintype A] [AddCommGroup A]
  [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p : A → ℝ} {σ : A → ℂ} {W : A → A → A → A → ℝ}
  {C ε t β : ℝ} {N R : ℕ} {E : (I → A) → Prop} {g h : (I → A) → A}

namespace Batch

variable (B : Batch A I U X Y)

/-- Visible inputs with enough completions and a possible deterministic
replacement pair of kernel weight at least `t`. -/
def selected (p : A → ℝ) (E : (I → A) → Prop) (g h : (I → A) → A)
    (W : A → A → A → A → ℝ) (t β : ℝ) (z : I → A) : Prop :=
  E z ∧ Heavy W t (g z) (h z) ∧ β ≤ B.share p z

omit [DecidableEq I] in
lemma local_budget (hp : IsLaw p) (hw : Swap p σ W ε) (hs : B.Sound E g h)
    (hβ : 0 ≤ β) (ht : 0 ≤ t) (L : A → Finset A) (hL : ∀ a, (L a).card ≤ R)
    (z : I → A) :
    B.share p z ≤
      avg (iid p) (fun u => mark (B.ok z u) *
        penalty W B.i B.j L (B.first z u) (B.second z u)) +
      R * t + β + mark (B.selected p E g h W t β z) := by
  let G := fun u => mark (B.ok z u) * penalty W B.i B.j L (B.first z u) (B.second z u)
  have hn : 0 ≤ avg (iid p) G := avg_nonneg (law_iid hp) fun u =>
    mul_nonneg (mark_nonneg _) (penalty_nonneg hw _ _ _ _ _)
  have hn' : 0 ≤ (R : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht
  by_cases hF : B.selected p E g h W t β z
  · rw [mark_true hF]
    exact (B.share_range hp z).2.trans
      (le_add_of_nonneg_left (add_nonneg (add_nonneg hn hn') hβ))
  rw [mark_false hF, add_zero]
  by_cases hlow : B.share p z ≤ β
  · exact hlow.trans (le_add_of_nonneg_left (add_nonneg hn hn'))
  have hlight (hz : E z) : ¬ Heavy W t (g z) (h z) :=
    fun h => hF ⟨hz, h, (not_le.mp hlow).le⟩
  calc
    _ ≤ avg (iid p) (fun u => G u + R * t) := by
      apply avg_mono (law_iid hp)
      intro u
      unfold G
      by_cases hok : B.ok z u
      · obtain ⟨hz, hx, hy, _⟩ := hs _ _ hok
        rw [mark_true hok, one_mul]
        have hb := atom_budget hw ht B.i B.j L hL (B.first z u) (B.second z u)
        rw [hx, hy, mark_false (hlight hz), add_zero] at hb
        exact hb
      · rw [mark_false hok, zero_mul, zero_add]
        exact hn'
    _ ≤ _ := by
      rw [avg_add, avg_const (law_iid hp)]
      exact le_add_of_nonneg_right hβ

/-- Any positive `β` satisfying the displayed budget gives a uniform lower
bound both on the surviving visible mass and on each completion probability. -/
lemma selected_mass (hp : IsLaw p) (hw : Swap p σ W ε) (hs : B.Sound E g h)
    (hC : 0 ≤ C) (hb : B.Bounded p C)
    (hN : Fintype.card X + Fintype.card Y = N) (hl : BroadLists p N R ε)
    (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hbudget : C * (10 * ε) + R * t + 2 * β ≤ avg (iid p) (B.share p)) :
    β ≤ mass p (B.selected p E g h W t β) := by
  obtain ⟨L, hL, hmiss⟩ := list_for_pair hl hN B.i
  have hpen := (hb (penalty W B.i B.j L) (penalty_nonneg hw B.i B.j L)).trans
    (mul_le_mul_of_nonneg_left (penalty_bound hp hw B.i B.j L hmiss) hC)
  have ht' := avg_mono (law_iid hp) (B.local_budget hp hw hs hβ ht L hL)
  simp only [avg_add, avg_const (law_iid hp)] at ht'
  rw [mass_avg]
  linarith only [ht', hbudget, hpen]

end Batch
end LogRank.Fusion
