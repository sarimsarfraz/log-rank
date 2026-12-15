module
public import LogRank.Marton.Square
public import LogRank.Marton.Four
public import LogRank.Park.Smooth

/-! Conditional entropy under changes of sample space, and the copy lower bound. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Two
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton

variable {Ω Λ A B C D E : Type} [Fintype Ω] [Fintype Λ] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] [Fintype E]

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem cond_swap (μ : Law Ω) (X : Ω → A) (Y : Ω → B) :
    (μ.push X).H + condH μ X Y = (μ.push Y).H + condH μ Y X := by
  rw [← chain,← chain]
  exact H_eq μ fun _ _ _ _ => by simp only [Prod.mk.injEq,and_comm]

theorem cond_exchange (μ : Law Ω) (F : Ω → A) (X : Ω → B) (Y : Ω → C) :
    condH μ F X + condH μ (fun x => (F x,X x)) Y =
      condH μ F Y + condH μ (fun x => (F x,Y x)) X := by
  have h : (μ.push (fun t => ((F t,X t),Y t))).H =
      (μ.push (fun t => ((F t,Y t),X t))).H := by
    refine H_eq μ fun _ _ _ _ => ?_
    simp only [Prod.mk.injEq,and_assoc,and_comm,and_left_comm]
  rw [chain,chain μ F X,chain μ (fun t => (F t,Y t)) X,chain μ F Y] at h
  linarith

theorem cond_transport (μ : Law Ω) (ν : Law Λ) (X : Ω → A) (Y : Ω → B)
    (U : Λ → A) (V : Λ → B)
    (h : μ.push (fun t => (X t,Y t)) = ν.push (fun t => (U t,V t))) :
    condH μ X Y = condH ν U V := by
  have h₁ : μ.push X = ν.push U := by
    have he := congrArg (fun p => p.push Prod.fst) h
    simpa only [push_comp,Function.comp_def] using he
  have h₂ := congrArg H h
  rw [chain,chain,h₁] at h₂
  exact add_left_cancel h₂

theorem copies_lower (μ : Law Ω) (F : Ω → A) (X : Ω → B) :
    condH μ F X ≤ condH (copies μ F) (fun t => X t.2) (fun t => X t.1) := by
  let ν := copies μ F
  let Z := fun t : Ω × Ω => (F t.1,X t.2)
  have h₁ : (ν.push Z).H = (μ.push F).H + condH μ F X := by
    rw [show (ν.push Z).H = _ from copies_mixed μ F F (fun _ _ he => he) X,chain]
  have h₂ : (ν.push (fun t => (Z t,X t.1))).H =
      (μ.push F).H + (condH μ F X + condH μ F X) := by
    refine Eq.trans ?_ (copies_pair μ F X X)
    refine H_eq ν fun _ _ _ _ => ?_
    simp only [Z,Prod.mk.injEq,and_comm,and_left_comm]
  rw [chain,h₁] at h₂
  have h₃ : condH ν Z (fun t => X t.1) ≤ condH ν (fun t => X t.2) (fun t => X t.1) :=
    condH_mono ν (fun _ _ _ _ he => (Prod.mk.inj he).2) _
  exact le_trans (by linarith only [h₂]) h₃

theorem cond_indep (μ : Law Ω) (X : Ω → A) (Y : Ω → B)
    (h : μ.push (fun t => (X t,Y t)) = (μ.push X).pair (μ.push Y)) :
    condH μ X Y = (μ.push Y).H := by
  have he := congrArg H h
  rw [chain,H_pair] at he
  exact add_left_cancel he

end LogRank.Park.Two
