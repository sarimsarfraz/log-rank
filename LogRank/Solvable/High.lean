module
public import LogRank.Solvable.High.Bounds

/-!
# From the inverse estimate to a constant coset and communication protocol

The bounds are uniform over all finite solvable groups, including all
finite nilpotent groups. The only premise outside group structure is
the inverse estimate stated in `LogRank.Solvable.InverseSpec`.
-/
@[expose] public section
noncomputable section
namespace LogRank.Solvable
open GroupEntropy GroupBranch Real
open scoped Classical

section
variable {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]

theorem coset_of_rank (hi : Inverse) (f : G → Bool) {r : ℕ} (hr : (productMatrix f).rank ≤ r) :
    ConstantCoset f (exp (10^15 * log (2*(r:ℝ)) ^ (3/4:ℝ))) := by
  have hp := (Products.rank_pos f).trans_le hr
  exact (High.descent (one_le_pow₀ (High.level_one hp))
    (High.threshold hi hp) (unitaryTable G) f hr).mono (High.coset_cost_le hp)

theorem protocol_of_rank (hi : Inverse) (f : G → Bool) {r : ℕ} (hr : (productMatrix f).rank ≤ r) :
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n:ℝ) ≤ exp (10^15 * log (2*(r:ℝ)) ^ (3/4:ℝ)) := by
  have hp := (Products.rank_pos f).trans_le hr
  obtain ⟨n,hn,hc⟩ := High.protocol (one_le_pow₀ (High.level_one hp))
    (High.threshold hi hp) f hr
  exact ⟨n,hn,hc.trans (High.cost_le hp)⟩

/-- Index measured in bits. The function is constant on a left coset. -/
theorem coset (hi : Inverse) (f : G → Bool) :
    ConstantCoset f (exp (10^15 * log (2*((productMatrix f).rank:ℝ)) ^ (3/4:ℝ))) :=
  coset_of_rank hi f le_rfl

/-- Deterministic two-party communication for the product matrix. -/
theorem protocol (hi : Inverse) (f : G → Bool) :
    ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧
      (n:ℝ) ≤ exp (10^15 * log (2*((productMatrix f).rank:ℝ)) ^ (3/4:ℝ)) :=
  protocol_of_rank hi f le_rfl

end

theorem coset_subpower (hi : Inverse) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] (f : G → Bool),
      ConstantCoset f (C * ((productMatrix f).rank:ℝ)^ε) := by
  refine ⟨High.factor ε,High.factor_pos ε,?_⟩
  intro G _ _ _ f
  exact (coset hi f).mono (High.cost_le_subpower (Products.rank_pos f) hε)

theorem subpower (hi : Inverse) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] (f : G → Bool),
      ∃ n : ℕ, Protocol (fun x y => f (x*y)) n ∧ (n:ℝ) ≤ C * ((productMatrix f).rank:ℝ)^ε := by
  refine ⟨High.factor ε,High.factor_pos ε,?_⟩
  intro G _ _ _ f
  obtain ⟨n,hn,hc⟩ := protocol hi f
  exact ⟨n,hn,hc.trans (High.cost_le_subpower (Products.rank_pos f) hε)⟩

end LogRank.Solvable
