module
public import LogRank.TwoThirds.Descent
public import LogRank.Solvable

/-!
# Products of solvable subgroups in an arbitrary ambient group

Use the existing pullback rank estimate and closure of finite solvable
groups under products. The only change is the improved cost function.
-/
@[expose] public section
noncomputable section
namespace LogRank.TwoThirds
open Real Products
open scoped Classical

theorem cover_on_of_sign (hs : SolvableTwoThirds) : SolvableCoverTwoThirdsOn := by
  intro G X Y _ _ a b l m t s ha hb f
  have h : RankBudget SolvableGroups twoThirdsCost := by
    intro T _ _ ht F
    let : Group.IsSolvable T := ht
    exact hs T F
  exact budget_cover twoThirdsCost_mono (fun _ => (exp_pos _).le) solvable_productClosed h ha hb f

theorem cover_on (hi : Inverse) : SolvableCoverTwoThirdsOn :=
  cover_on_of_sign (solvable hi)

theorem cover (hi : Inverse) : SolvableCoverTwoThirds := by
  intro G _ _ l t ht f
  rw [two_mul,show 4*l = 2*(l+l) by omega]
  exact cover_on hi G G G id id l l t t ht ht f

end LogRank.TwoThirds
