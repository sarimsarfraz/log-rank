module
public import LogRank.Interaction.Orbit.Cost
public import LogRank.Interaction.Hidden

/-! Uniform logarithmic cost of an interacting orbit. -/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Heat Finset Real
open scoped Classical

variable {Q V Ω : Type} [Group Q] [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype Ω]
    (ρ : Q →* AddMonoid.End V) {m d R : ℝ}

def shiftBudget (m d R : ℝ) : ℝ := 32 * 10^8 * m^2 * (1 + log d) * log R

theorem shiftBudget_nn (hd : 1 ≤ d) (hR : 1 ≤ R) (m : ℝ) : 0 ≤ shiftBudget m d R := by
  have := log_nonneg hd
  have := log_nonneg hR
  unfold shiftBudget
  positivity

namespace Orbit

omit [AddCommGroup V] in
theorem H_push_bound (μ : Law Ω) (X : Ω → V) {S : Finset V}
    (hs : ∀ w, 0 < μ w → X w ∈ S) (hcard : (S.card:ℝ) ≤ d) :
    (μ.push X).H ≤ log d := by
  obtain ⟨w,hw⟩ := μ.exists_pos
  refine ((μ.push X).H_le_log_card S ?_).trans (log_le_log
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨X w,hs w hw⟩)) hcard)
  intro x hx
  obtain ⟨u,hu,rfl⟩ := (μ.push_pos_iff X x).mp hx
  exact hs u hu

omit [AddCommGroup V] in
theorem budget_bound {ν : Law V} {h : ℝ} (he : ν.H ≤ 10^8*m^2*(1+h))
    (hh : h ≤ log d) (hr : 1 ≤ R) :
    32 * ν.H * log R ≤ shiftBudget m d R := by
  unfold shiftBudget
  apply mul_le_mul_of_nonneg_right _ (log_nonneg hr)
  have hu := he.trans (mul_le_mul_of_nonneg_left (add_le_add_right hh 1)
    (by positivity : 0 ≤ 10^8*m^2))
  linarith only [hu]

end Orbit

/-- The stationary case of the hidden-list argument. The transition
law is required to spread the displacement uniformly over its orbit. -/
theorem orbit_cost (μ : Law Ω) (X Y a b : Ω → V) (P : Law V)
    (hm : 1 ≤ m) (hP : ∀ z, 0 < P z → -log (P z) ≤ m)
    (hstation : μ.push X = μ.push Y)
    (hstep : ∀ w, 0 < μ w → Y w - X w = b w - a w)
    (ha : ∀ w, 0 < μ w → (posterior μ X w).push a = P)
    (hb : ∀ w, 0 < μ w → (posterior μ X w).push b = P)
    {θ : V} (hspread : μ.push (fun w => Y w-X w) = (uniform Q).push (fun g => ρ g θ))
    {S : Finset V} (hs : ∀ w, 0 < μ w → X w ∈ S) (hcard : (S.card:ℝ) ≤ d)
    (ho : ∀ x ∈ S, (addOrderOf x:ℝ) ≤ R) :
    orbitCost ρ θ ≤ shiftBudget m d R := by
  obtain ⟨ν,he,hv⟩ := stationary_shift μ X Y a b P hm hP hstation hstep ha hb
  obtain ⟨w,hw⟩ := μ.exists_pos
  have hr : 1 ≤ R := (Nat.one_le_cast.mpr (addOrderOf_pos _)).trans (ho _ (hs w hw))
  exact (Orbit.cost_of_tv μ X Y ρ hstation hspread hs ho ν (hv.trans (by norm_num))).trans
    (Orbit.budget_bound he (Orbit.H_push_bound μ X hs hcard) hr)

end LogRank.Interaction
