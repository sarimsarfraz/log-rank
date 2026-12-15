module
public import LogRank.PowersSpec
public import LogRank.PowersBlocks.Long

/-!
# Rank reduction for integer matrices with entries of absolute value ≤ 1

The conclusion includes the short comparison, with cutoff U/8,
and the long comparison without any cutoff. Both inequalities follow
from the same ensemble under the failure of the rank-halving alternative.
-/
public section
namespace LogRank.Powers
open PowersBlocks PowersRank Real
open scoped Classical

theorem rank_reduction : RankReduction := by
  intro X Y _ _ M p m U R ha hr hU hu hm hd
  refine or_iff_not_imp_left.mpr fun hn => ?_
  push Not at hn
  obtain ⟨r,h₁,h₂,e,hi,hc,hb⟩ := adaptRows M p hr (exp_large hU) ha hn
  have h := ratio_scale hm hU hu hd
  have hp : 0 < R := by omega
  have hR : R ≤ 3*Fintype.card (Fin r) := by rwa [Fintype.card_fin]
  have ht : log (Fintype.card (Fin r):ℝ) ≤ log (R:ℝ)/U * U := by
    rw [Fintype.card_fin]
    exact dimension_scale (by omega) h₂ hU
  exact ⟨short_lift e h hm hp hR ht hi hc (hb m),long_lift e h hm hp hR ht hi hc (hb m)⟩

end LogRank.Powers
