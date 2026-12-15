module
public import LogRank.Degree.Test
public import LogRank.Composition.Protocol

/-! From the test on actual composition factors to communication. -/
@[expose] public section
noncomputable section
namespace LogRank.Degree
open GroupEntropy AltChart Layers LinearNormalizer Chief Charts Real
open scoped Classical Matrix

variable {G H S ι : Type} [Group G] [Group H] [Group S] [Fintype ι] [DecidableEq ι]
  {r : ℕ} {B : ℝ}

open LogRank.Composition

lemma degree_budget (hr : 0 < r) :
    budget r (primitiveBudget r ((L r)^40)) ≤ (L r)^40965 := by
  have hL := one hr
  have h₀ : 0 ≤ (L r)^40 := zero_le_one.trans (one_le_pow₀ hL)
  have h₁ : primitiveBudget r ((L r)^40) ≤ (L r)^(grow 5 40) :=
    inflate hr h₀ le_rfl le_rfl 5
  refine max_le ?_ le_rfl
  refine (pow_le_pow_left₀ (budget_nonneg _ h₀) h₁ _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hL (by decide)

theorem protocol [Fintype G] (h : LocalProfile.Condition G r ((L r)^40))
    (f : G → Bool) (hr : (productMatrix f).rank ≤ r) {X Y : Type}
    (x : X → G) (y : Y → G) :
    ∃ k : ℕ, Protocol (fun i j => f (x i * y j)) k ∧ (k:ℝ) ≤ Composition.cost r := by
  have hr' := (Products.rank_pos f).trans_le hr
  obtain ⟨P,_,_,δ,_,_,_,U,p,F,hi,hsur,hf,hF,hd⟩ := Charts.factor f
  have hδ := hd.trans hr
  have hP := LocalProfile.profile (h.of_surjective p hsur)
    (one_le_pow₀ (one hr')) (U := U) hi hδ
  obtain ⟨Λ,_,_,a,ha,hs,hw⟩ := parametrize hP hr' U hδ
  have hw' : Width (U.mat ∘ a) ((2*r)^40965) := by
    refine Coordinate.width_mono hw ?_
    rw [show (2+(40962+1):ℕ) = 40965 from rfl]
    exact pow_le_pow_left₀ (Nat.zero_le _) (hδ.trans (by omega : r ≤ 2*r)) 40965
  have hs' := hs.mono (degree_budget hr')
  obtain ⟨k,hk,hc⟩ := Charts.protocol hs' hs' (one_le_pow₀ (one hr'))
    U.mat (f := F) hF hw' hw' ha ha (p ∘ x) (p ∘ y)
  exact ⟨k,by simpa only [hf,Function.comp_apply,map_mul] using hk,hc.trans (rank_term hr')⟩

end LogRank.Degree
