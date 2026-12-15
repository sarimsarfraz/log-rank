module
public import LogRank.Composition.Cost
public import LogRank.CompositionSpec
public import LogRank.Layers.Profile
public import LogRank.Charts.Protocol
public import LogRank.Charts.Active

/-! Communication from the composition factors of the input group. -/
@[expose] public section
noncomputable section
namespace LogRank.Composition
open GroupEntropy AltChart Layers LinearNormalizer Chief Charts Real
open scoped Classical Matrix

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
  {r : ℕ} {B : ℝ}

theorem to_profile (hc : CompositionBound G B) {C : ℝ} (hb : B ≤ C) (hs : 36 ≤ C) :
    Profile G C := by
  intro H hh S _ _ hn p hp
  have : Finite S := Finite.of_surjective p hp
  rcases hc H hh S hn p hp with h|⟨m,⟨e⟩⟩
  · exact Or.inl (Sections.Small.of_order (h.trans hb))
  rcases le_or_gt 7 m with hm|hm
  · exact Or.inr ⟨m,hm,⟨e⟩⟩
  exact Or.inl ((small_alt (show m ≤ 6 by omega) (by norm_num; exact hs : (6:ℝ)^2 ≤ C)).of_injective
    e.toMonoidHom e.injective)

theorem parametrize (hp : Profile G B) (hr : 0 < r)
    (U : URep G ι) (hd : Fintype.card ι ≤ r) : Parametrized U (budget r B) := by
  have ht := threshold_one (B := B) hr
  have hn := RelativeNormalizer.bound_of_threshold ht (threshold_index hr)
  have h := from_profile (hp.mono (le_max_left B ((L r)^40)))
    (budget_nonneg r (zero_le_one.trans ht)) (budget_ge ht r) hn U hd
  obtain ⟨Λ,_,_,a,ha,hs,hw⟩ := h
  exact ⟨Λ,inferInstance,inferInstance,a,ha,hs.mono (threshold_budget hr),hw⟩

/-- The representative maps depend only on the active unitary model.
They work with arbitrary separate private maps into the group. -/
theorem communicate (hp : Profile G B) (f : G → Bool) (hr : (productMatrix f).rank ≤ r)
    {X Y : Type} (x : X → G) (y : Y → G) :
    ∃ k : ℕ, Protocol (fun i j => f (x i * y j)) k ∧
      (k:ℝ) ≤ max ((budget r B)^218) (twoThirdsCost ((2*r)^40965 * (2*r)^40965)) := by
  have hr' := (Products.rank_pos f).trans_le hr
  obtain ⟨P,_,_,δ,_,_,_,U,p,F,_,hsur,hf,hF,hd⟩ := Charts.factor f
  have hδ := hd.trans hr
  obtain ⟨Λ,_,_,a,ha,hs,hw⟩ := parametrize (hp.of_surjective p hsur) hr' U hδ
  have hw' : Width (U.mat ∘ a) ((2*r)^40965) := by
    refine Coordinate.width_mono hw ?_
    rw [show (2+(40962+1):ℕ) = 40965 from rfl]
    exact pow_le_pow_left₀ (Nat.zero_le _) (hδ.trans (by omega : r ≤ 2*r)) 40965
  have hB : 1 ≤ budget r B := le_max_of_le_right (one_le_pow₀ (one hr'))
  obtain ⟨k,hk,hc⟩ := Charts.protocol hs hs hB U.mat (f := F) hF hw' hw' ha ha (p ∘ x) (p ∘ y)
  exact ⟨k,by simpa only [hf,Function.comp_apply,map_mul] using hk,hc⟩

theorem communicate_small (hp : Profile G ((L r)^40)) (f : G → Bool)
    (hr : (productMatrix f).rank ≤ r) {X Y : Type} (x : X → G) (y : Y → G) :
    ∃ k : ℕ, Protocol (fun i j => f (x i * y j)) k ∧ (k:ℝ) ≤ cost r := by
  obtain ⟨k,hk,hc⟩ := communicate hp f hr x y
  exact ⟨k,hk,hc.trans (transfer_small ((Products.rank_pos f).trans_le hr))⟩

end LogRank.Composition
