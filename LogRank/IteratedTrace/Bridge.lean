module
public import LogRank.IteratedTrace.Sign
public import LogRank.IteratedTrace.Dyadic
public import LogRank.MultiplicativeWalk.Adaptive

/-! Interpret the adaptive sign game inside the iterated trace game. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}
variable {χ : I → X → Bool} {i : I} {M : X → Y → Bool}

namespace MWBridge

open MultiplicativeWalk (Defend Adaptive)

lemma fitted (hg : MultiplicativeWalk.Fits S V g) : Fits V S g := by
  obtain ⟨u,hu,he⟩ := hg
  exact (fits hu S).congr he

lemma original (hg : Fits V S g) : MultiplicativeWalk.Fits S V g := by
  obtain ⟨u,hu,he⟩ := hg
  exact ⟨u,hu,fun x hx => by simpa only [clip_apply,ite_eq_left hx] using congrFun he x⟩

lemma varying {p : X → Bool} (hh : ¬ MultiplicativeWalk.Flat S p) : Varies p S :=
  (flat_or_varies p S).resolve_left hh

variable [Fintype X]

theorem play {g : X → Bool} (hp : Defend χ g h S V) :
    Play (levels χ) 2 (fun x => sign (g x)) h S V := by
  induction h generalizing S V with
  | zero => exact fitted hp.start
  | succ h ih =>
    refine ⟨fitted hp.start,fun A ha _ => ?_⟩
    rcases hp.2 A ha with ⟨b,hb⟩|⟨j,hj,U,hu,he⟩
    · exact Or.inl ⟨sign b,fun x hx => congrArg sign (hb x hx)⟩
    have hu' (v : X → ℝ) (hv : v ∈ U) : MultiplicativeWalk.Fits A (cross V A χ j) v := by
      obtain ⟨h₁,h₂⟩ := hu _ hv
      apply original
      apply fits_cross (fitted h₁)
      exact (fitted h₂).congr (fun x _ => mul_comm _ _)
    have hx := ih (he.transfer Subset.rfl hu')
    exact Or.inr ⟨pair j,(varying hj).nonempty,fun _ => hx.restrict (filter_subset _ _)⟩

theorem ready [Fintype Y] (hp : Adaptive χ M V h) : Ready (levels χ) 2 (signs M) h univ univ V :=
  fun y _ => play (hp y)

end MWBridge

end LogRank.IteratedTrace
