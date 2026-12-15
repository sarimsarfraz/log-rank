module
public import LogRank.Layers.Combine
public import LogRank.Chief.Construction

/-! From composition factors and normalizer quotients to simultaneous charts. -/
@[expose] public section
noncomputable section
namespace LogRank.Layers
open AltChart AltSlots GroupEntropy Interaction.Clifford Chief Charts Coordinate Finset
open scoped Classical Matrix

variable {G H Γ ι A : Type} [Group G] [Group H] [Group Γ]
  [Fintype G] [Fintype H] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype A]

open Real
variable {r : ℕ} {b : ℝ}

lemma cutoff_self (r : ℕ) (hb : 0 ≤ b) : b ≤ (cutoff r b)^2 := by
  have hc : 1 ≤ cutoff r b := le_trans (by norm_num) (cutoff_large hb)
  have h : b ≤ cutoff r b := by
    unfold cutoff
    nlinarith only [hb, log_natCast_nonneg r, sq_nonneg (b + log r)]
  exact h.trans (le_self_pow₀ hc (by decide))

/-- The section bound on the parameter group is the square of the
alternating degree cutoff. There is no dependence on the length of
the series or the number of factors in a layer. -/
theorem from_profile {b₀ : ℝ} (hp : Profile G b₀) (hb : 0 ≤ b) (hle : b₀ ≤ b)
    (hn : RelativeNormalizer.Bound r b₀ b)
    (U : URep G ι) (hr : Fintype.card ι ≤ r) : Parametrized U ((cutoff r b)^2) := by
  let q := ⌊cutoff r b⌋₊
  have h : 0 ≤ cutoff r b := le_trans (by norm_num) (cutoff_large hb)
  have hq : (q:ℝ)^2 ≤ (cutoff r b)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le h) _
  obtain ⟨R,_,hl,hs⟩ := series_exists (hp.mono hle) (cutoff_self r hb) hq
  refine series R hb hn hp ?_ U hr
  intro i hi hbig
  obtain ⟨m,hm,_,I,_,_,he⟩ := hl i hi hbig
  exact ⟨hs i hi.le,m,((Nat.floor_lt h).mp hm).le,I,inferInstance,he⟩

end LogRank.Layers
