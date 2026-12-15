module
public import LogRank.ParkTwo.Conditional

/-! Entropy recovered from two marks, the input sum, and one input. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Two
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

variable {G : Type} [AddCommGroup G] [Fintype G]

def marked (X Z : Ω → G) (t : Ω × G × G) :=
  (X t.1+t.2.1,Z t.1+t.2.2)

def both (X Z : Ω → G) (s : Ω) := X s + Z s

theorem marked_subadd (μ : Law Ω) (X Z : Ω → G) (Y : Law G) :
    ((μ.pair (Y.pair Y)).push (marked X Z)).H ≤
      (μ.push X ⊛ Y).H + (μ.push Z ⊛ Y).H := by
  have h := subadd (μ.pair (Y.pair Y)) (fun t => X t.1+t.2.1) (fun t => Z t.1+t.2.2)
  rw [push_sum μ (Y.pair Y) X Prod.fst,push_sum μ (Y.pair Y) Z Prod.snd,
      pair_fst,pair_snd] at h
  exact h

/-- The two noisy observations reveal their sum. -/
theorem marked_sum (μ : Law Ω) (X Z : Ω → G) (Y : Law G) :
    condH (μ.pair (Y.pair Y)) (marked X Z) (fun t => both X Z t.1) ≤
      inter (μ.push (both X Z)) (Y ⊛ Y) := by
  let P := fun t : Ω × G × G => both X Z t.1 + (t.2.1 + t.2.2)
  have h : ∀ a b, marked X Z a = marked X Z b → P a = P b := by
    intro a b he
    have h' := congrArg row he
    simpa only [P,marked,row,both,add_add_add_comm (X a.1) a.2.1,
      add_add_add_comm (X b.1) b.2.1] using h'
  refine (condH_mono (μ.pair (Y.pair Y)) (fun a b _ _ => h a b) _).trans_eq ?_
  unfold inter
  rw [← condH_row]
  refine cond_transport _ _ _ _ _ _ ?_
  apply ext_E
  intro f
  simp only [P,E_push,E_pair,E_conv,row]

/-- The sum, the input on the left and both marks recover each
individual input and each additive noise. -/
theorem marked_chain (μ : Law Ω) (X Z : Ω → G) (Y : Law G) :
    ((μ.pair (Y.pair Y)).push (marked X Z)).H +
      condH (μ.pair (Y.pair Y)) (marked X Z) (fun t => both X Z t.1) +
      condH (μ.pair (Y.pair Y)) (fun t => (marked X Z t,both X Z t.1)) (fun t => X t.1) =
        (μ.push (fun s => (X s,Z s))).H + (Y.H+Y.H) := by
  rw [← chain,← chain,← H_pair Y Y,← H_pair]
  have h : (μ.pair (Y.pair Y)).push (fun t => ((X t.1,Z t.1),t.2)) =
      (μ.push (fun s => (X s,Z s))).pair (Y.pair Y) := by
    apply ext_E
    intro f
    simp only [E_push,E_pair]
  rw [← h]
  refine H_eq _ fun a b _ _ => ?_
  simp only [marked,both,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨hl,hr⟩,hs⟩,hx⟩
    rw [hx] at hs hl
    have hz := add_left_cancel hs
    rw [hz] at hr
    exact ⟨⟨hx,hz⟩,Prod.ext (add_left_cancel hl) (add_left_cancel hr)⟩
  · rintro ⟨⟨hx,hz⟩,hs⟩
    simp only [hx,hz,hs,and_self]

theorem translate_marks (hb : ∀ x : G, x+x = 0) (μ : Law Ω) (X Z : Ω → G) (Y : Law G) :
    condH (μ.pair (Y.pair Y)) (fun t => (marked X Z t,both X Z t.1)) (fun t => X t.1) =
      condH (μ.pair (Y.pair Y)) (marks (both X Z) X) (fun t => X t.1) := by
  have he (t : Ω × G × G) : Z t.1 + t.2.2 = both X Z t.1 + (X t.1+t.2.2) := by
    rw [both,add_add_add_comm,hb,zero_add]
  have hr (a b : Ω × G × G) :
      (marked X Z a,both X Z a.1) = (marked X Z b,both X Z b.1) ↔
        marks (both X Z) X a = marks (both X Z) X b := by
    simp only [Prod.mk.injEq,marked,marks,he a,he b]
    constructor
    · rintro ⟨⟨hl,hr⟩,hs⟩
      rw [hs] at hr
      exact ⟨hs,hl,add_left_cancel hr⟩
    · rintro ⟨hs,hl,hr⟩
      exact ⟨⟨hl,by rw [hs,hr]⟩,hs⟩
  exact le_antisymm (condH_mono _ (fun a b _ _ => (hr a b).mp) _)
    (condH_mono _ (fun a b _ _ => (hr a b).mpr) _)

end LogRank.Park.Two
