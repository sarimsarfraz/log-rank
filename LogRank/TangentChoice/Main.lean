module
public import LogRank.TangentChoice.Start
public import LogRank.TangentChoice.Budget

/-! Simultaneous parameters for the arity recurrence. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

theorem choice (C : ℝ) (L Lr : ℕ) (hC : 1 ≤ C) :
    Choice C L Lr (degree C + 1) 1200 (height (degree C) L Lr) := by
  intro I _ K D e n hK hD he he' hn hk hd hd'
  obtain ⟨p,N,h⟩ := schedule hK hD he he' hC hn hk hd hd'
  dsimp only
  rw [root_power hK]
  have v := h.levels
  have hh := large_nat h.large
  refine ⟨by omega,h.large,N,stride,v.final,h.size le_rfl,?_⟩
  intro t ht j hj hj' m hm hm'
  have hi := h.index ht.le
  refine ⟨h.size ht.le,count_index h.large v.dimension rfl hi hm',p,
    allowance _ t,?_,h.budget ht.le hj hj' hm hm',h.charge_bound ht.le⟩
  apply v.bounded.trans
  exact pow_le_pow_right₀ (by linarith only [v.dimension]) (by omega)

/-- The degree, both threshold exponents and the small-factor power
are independent of the dimensions, input law and recurrence level. -/
theorem choices : Choices :=
  fun C L Lr hC => ⟨degree C+1,height (degree C) L Lr,1200,
    Nat.succ_pos _,height_pos _ _ _,by decide,choice C L Lr hC⟩
end LogRank.TangentArity.Cut
