module
public import LogRank.Layers.Scale

/-! The simple group input is only needed up to the square of the degree. -/
@[expose] public section
noncomputable section
namespace LogRank.Layers
open AltChart AltSlots GroupEntropy Interaction.Clifford Chief Charts Coordinate Finset
open scoped Classical Matrix

variable {G H Γ ι A : Type} [Group G] [Group H] [Group Γ]
  [Fintype G] [Fintype H] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype A]

open Real LinearNormalizer

theorem quadratic (hs : SimpleOrderQuadratic) : SimpleOrderBound := by
  obtain ⟨K,hK,hs⟩ := hs
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt K (show (1:ℝ) < 3/2 by norm_num)
  refine ⟨n+2,?_⟩
  intro S δ _ _ _ _ _ _ h ρ hi hu
  refine (hs S δ h ρ hi hu).imp_left fun hh => hh.trans ?_
  have hd := Fintype.card_pos (α := δ)
  have hx := TwoThirds.half_le_log hd
  rw [pow_add]
  apply mul_le_mul (hn.le.trans (pow_le_pow_left₀ (by norm_num) (one_half hd) n))
    (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _)
    (zero_le_one.trans (one_le_pow₀ (one hd)))

theorem dichotomy (hs : SimpleOrderBound) :
    ∃ c : ℕ, ∀ r : ℕ, 0 < r → Dichotomy r ((L r)^c) := by
  obtain ⟨C,hs⟩ := hs
  refine ⟨3*C,?_⟩
  intro r hr S δ _ _ _ _ _ _ hn U hi hd
  refine (hs S δ hn U.mat hi U.inv).imp_left fun h => Sections.Small.of_order ?_
  rw [pow_mul]
  exact h.trans (pow_le_pow_left₀ (zero_le_one.trans (one Fintype.card_pos))
    (square_scale hr Fintype.card_pos hd) C)

end LogRank.Layers
