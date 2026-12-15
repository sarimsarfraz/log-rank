module
public import LogRank.SolvableSpec
public import LogRank.SolvableSquare.Inverse
public import LogRank.Solvable.High
public import LogRank.Stretched.Sign.Covers

/-!
# The unconditional solvable group bounds

No bound on derived length, nilpotency class or image size is needed.
For a product cover, the ambient group itself can be arbitrary.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real Products
open scoped Classical

theorem solvable_stretched : SolvableStretched := by
  intro G _ _ _ f
  exact Solvable.protocol solvable_inverse f

theorem nilpotent_stretched : NilpotentStretched := by
  intro G _ _ _ f
  exact solvable_stretched G f

theorem solvable_coset : SolvableCoset := by
  intro G _ _ _ f
  exact Solvable.coset solvable_inverse f

theorem solvable_subpower : GroupSubpower SolvableGroups := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := Solvable.subpower solvable_inverse hε
  refine ⟨C,hC,?_⟩
  intro G _ _ hg f
  let : Group.IsSolvable G := hg
  exact h G f

lemma solvable_productClosed : ProductClosed SolvableGroups where
  pi n T _ _ h := by
    choose d hd using fun i => (show Group.IsSolvable (T i) from h i).solvable
    let m := ∑ i, d i
    refine ⟨m,le_bot_iff.mp ?_⟩
    intro x hx
    refine Subgroup.mem_bot.mpr ?_
    funext i
    have hv : x i ∈ Subgroup.derivedSeries (T i) m :=
      Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom T i) m
        (Subgroup.mem_map_of_mem (Pi.evalMonoidHom T i) hx)
    have hi : d i ≤ m := Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have ht := Subgroup.derivedSeries_antitone (T i) hi hv
    rw [hd] at ht
    exact Subgroup.mem_bot.mp ht
  prod U V _ _ _ _ hu hv := by
    let : Group.IsSolvable U := hu
    let : Group.IsSolvable V := hv
    exact inferInstanceAs (Group.IsSolvable (U × V))

lemma solvableCost_mono : Monotone solvableCost := by
  intro r s hrs
  have h := stretchedCost_mono hrs
  unfold stretchedCost at h
  unfold solvableCost
  rw [exp_le_exp] at h ⊢
  linarith only [h]

theorem solvable_cover_stretched_on : SolvableCoverStretchedOn := by
  intro G X Y _ _ a b l m t s ha hb f
  have h : RankBudget SolvableGroups solvableCost := by
    intro T _ _ ht F
    let : Group.IsSolvable T := ht
    exact solvable_stretched T F
  exact budget_cover solvableCost_mono (fun _ => (exp_pos _).le) solvable_productClosed h ha hb f

theorem solvable_cover_stretched : SolvableCoverStretched := by
  intro G _ _ l t ht f
  rw [two_mul,show 4*l = 2*(l+l) by omega]
  exact solvable_cover_stretched_on G G G id id l l t t ht ht f

theorem solvable_cover_subpower_on : GroupCoverSubpowerOn SolvableGroups :=
  group_cover_subpower_on solvable_productClosed solvable_subpower

theorem solvable_cover_subpower : GroupCoverSubpower SolvableGroups :=
  group_cover_subpower solvable_productClosed solvable_subpower

end LogRank
