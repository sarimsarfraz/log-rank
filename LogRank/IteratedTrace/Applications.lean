module
public import LogRank.IteratedTrace.Main
public import LogRank.MultiplicativeWalk.Connected
public import LogRank.MultiplicativeWalk.Polynomial

/-! Improved bounds for private paths, polynomial columns and connected index sets. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}


open Real MultiplicativeWalk

theorem paths_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
      (χ : I → X → Bool) (M : X → Y → Bool) (V : Space X) (d h : ℕ),
      1 ≤ d → 1 ≤ h → finrank ℝ V ≤ d → Paths χ M V h →
      ∃ n : ℕ, Protocol M n ∧ (n:ℝ) ≤ C *
        ((d:ℝ) * log (2*d)^21 * (h * log (2+(Fintype.card I:ℝ)))^h) ^ (1/((3:ℝ)+h)) := by
  obtain ⟨C,hC,hb⟩ := adaptive_bound
  exact ⟨C,hC,fun χ M V d h hd hh hv hp => hb χ M V d h hd hh hv (hp.adaptive hh)⟩

theorem polynomial_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
      (χ : I → X → Bool) (M : X → Y → Bool) (d h t : ℕ),
      1 ≤ d → 1 ≤ h → finrank ℝ (polynomials χ (h+t)) ≤ d →
      (∀ y, (fun x => sign (M x y)) ∈ polynomials χ t) →
      ∃ n : ℕ, Protocol M n ∧ (n:ℝ) ≤ C * bound d h (h*log (2+(Fintype.card I:ℝ))) := by
  obtain ⟨C,hC,hb⟩ := adaptive_bound
  exact ⟨C,hC,fun χ M d h _ hd hh hv hp => hb χ M _ d h hd hh hv (adaptive_polynomial hp)⟩

theorem fourth_root :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
      (χ : I → X → Bool) (M : X → Y → Bool) (V : Space X) (d : ℕ),
      1 ≤ d → finrank ℝ V ≤ d → Adaptive χ M V 1 →
      ∃ n : ℕ, Protocol M n ∧ (n:ℝ) ≤
        C * ((d:ℝ) * log (2*d)^21 * log (2+(Fintype.card I:ℝ)))^(1/4:ℝ) := by
  obtain ⟨C,hC,hb⟩ := adaptive_bound
  refine ⟨C,hC,?_⟩
  intro X Y I _ _ _ χ M V d hd hv hp
  simpa only [bound,Nat.cast_one,one_mul,pow_one,show (3:ℝ)+1 = 4 by norm_num] using
    hb χ M V d 1 hd le_rfl hv hp

theorem separated :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
      (χ : I → X → Bool) (M : X → Y → Bool) (V : Space X) (d : ℕ),
      1 ≤ d → finrank ℝ V ≤ d → Separates χ M V →
      ∃ n : ℕ, Protocol M n ∧ (n:ℝ) ≤
        C * ((d:ℝ) * log (2*d)^21 * log (2+(Fintype.card I:ℝ)))^(1/4:ℝ) := by
  obtain ⟨C,hC,hb⟩ := fourth_root
  exact ⟨C,hC,fun χ M V d hd hv hp => hb χ M V d hd hv hp.adaptive⟩

theorem connected :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
      {m : ℕ} (u : X → Cube m) (v : J → Cube m) (p : Y → J) (steps : I → Cube m)
      (d : ℕ), 1 ≤ d → (Matrix.of fun x j => sign (parity (u x) (v j))).rank ≤ d →
      Connected v steps →
      ∃ n : ℕ, Protocol (fun x y => parity (u x) (v (p y))) n ∧ (n:ℝ) ≤
        C * ((d:ℝ) * log (2*d)^21 * log (2+(Fintype.card I:ℝ)))^(1/4:ℝ) + 1 := by
  obtain ⟨C,hC,hb⟩ := fourth_root
  refine ⟨C,hC,?_⟩
  intro X Y I J _ _ _ _ m u v p steps d hd hr hp
  obtain ⟨q,hq⟩ := connected_defend hp u p
  rw [Matrix.rank_eq_finrank_span_cols] at hr
  obtain ⟨n,hn,h₁⟩ := hb _ _ _ _ hd ((Submodule.finrank_map_le (multiply q) _).trans hr) hq
  have ht := adjust_protocol q hn
  have hh : Adjust q (Adjust q (fun x y => parity (u x) (v (p y)))) =
      fun x y => parity (u x) (v (p y)) := by
    funext x y
    cases hx : q x <;> simp [Adjust,MultiplicativeWalk.twist,hx]
  rw [hh] at ht
  exact ⟨_,ht,by push_cast; exact add_le_add_left h₁ _⟩

end LogRank.IteratedTrace
