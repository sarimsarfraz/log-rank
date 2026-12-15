module
public import LogRank.ParkTwo.Main

/-! Arbitrary side information and support-restricted inputs. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Two
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem cond_nested (μ : Law Ω) (F : Ω → A) (B : Ω → B) (C : Ω → C) :
    condH μ (fun t => (F t,B t)) C = μ.E (fun t => condH (posterior μ F t) B C) := by
  have h₁ : (μ.push (fun t => ((F t,B t),C t))).H =
      (μ.push (fun t => (F t,B t,C t))).H := by
    refine H_eq μ fun _ _ _ _ => ?_
    simp only [Prod.mk.injEq,and_assoc]
  have h₂ : condH μ F (fun t => (B t,C t)) =
      condH μ F B + μ.E (fun t => condH (posterior μ F t) B C) := by
    rw [condH_eq,condH_eq,← E_add]
    exact μ.E_congr fun _ _ => chain _ _ _
  rw [chain,chain μ F B,chain μ F (fun t => (B t,C t)),h₂] at h₁
  linarith

def marks (F : Ω → A) (X : Ω → G) (t : Ω × G × G) :=
  (F t.1,X t.1+t.2.1,X t.1+t.2.2)

theorem marks_loss (μ : Law Ω) (F : Ω → A) (X : Ω → G) (Y : Law G) :
    condH (μ.pair (Y.pair Y)) (marks F X) (fun t => X t.1) =
      μ.E (fun t => loss ((posterior μ F t).push X) Y) := by
  rw [show condH (μ.pair (Y.pair Y)) (marks F X) (fun t => X t.1) = _ from
      cond_nested (μ.pair (Y.pair Y)) (fun t => F t.1)
        (fun t => (X t.1+t.2.1,X t.1+t.2.2)) (fun t => X t.1)]
  refine ((μ.pair (Y.pair Y)).E_congr
    (g := fun t => loss ((posterior μ F t.1).push X) Y) ?_).trans ?_
  · intro t ht
    rw [posterior_noise μ F (Y.pair Y) ht]
    unfold loss
    refine cond_transport _ _ _ _ _ _ ?_
    apply ext_E
    intro f
    simp only [E_push,E_pair,observation]
  simp only [E_pair,E_const]

end LogRank.Park.Two
namespace LogRank.Park
open Entropy Entropy.Law Heat Marton
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Two observations with common side information, using only the
original input support in the noise hypothesis. -/
theorem two_conditional (μ : Law Ω) (F : Ω → A) (X : Ω → G)
    (Y : Law G) (T : ℕ) (hT : 0 < T) (θ ε : ℝ) (hθ : θ < 1/2)
    (h : ∀ j < T, ∀ U : Law G, U.AC (μ.push X) → inter U (Y.walk j) ≤ θ*U.H + ε) :
    condH (μ.pair (Y.pair Y)) (fun t => (F t.1,X t.1+t.2.1,X t.1+t.2.2))
      (fun t => X t.1) ≤ (ε + condH μ F X/T)/(1/2-θ) := by
  change condH (μ.pair (Y.pair Y)) (Two.marks F X) (fun t => X t.1) ≤ _
  rw [Two.marks_loss μ F X Y,condH_eq]
  refine (μ.E_mono (g := fun t =>
    (ε + ((posterior μ F t).push X).H/T)/(1/2-θ)) ?_).trans_eq ?_
  · intro t ht
    exact two_support Y T hT θ ε hθ _ (fun j hj U hu =>
      h j hj U (hu.trans (Two.fiber_ac μ F X ht)))
  simp only [mean_div,E_add,E_const]

end LogRank.Park
