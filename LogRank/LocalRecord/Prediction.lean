module
public import LogRank.Stretched.Events
public import LogRank.Stretched.Scale
public import LogRank.Heat.Asymmetric

/-!
# Selecting one completion of a record

If using an independent completion at the same record is accurate,
there is a deterministic choice with at most the same error. A choice
is provided even outside the support, where it has no effect.
-/
@[expose] public section
noncomputable section
namespace LogRank.LocalRecord
open Entropy Entropy.Law Finset Real Heat
open Stretched (prob_or prob_mono_on prob_push prob_union_le absorb_exp)
open scoped Classical

variable {Ω R : Type} [Fintype Ω] (ν : Law Ω) (F : Ω → R)

def copies := ν.joint (posterior ν F)

theorem copies_pos {x y : Ω} (h : 0 < copies ν F (x,y)) :
    0 < ν x ∧ 0 < ν y ∧ F y = F x := by
  have hx := pos_of_mul_pos_left h ((posterior ν F x).nn _)
  exact ⟨hx,(posterior_pos_iff ν F hx y).mp (pos_of_mul_pos_right h (ν.nn _))⟩

theorem copies_swap (P : Ω → Ω → Prop) :
    (copies ν F).prob (fun z => P z.1 z.2) =
      (copies ν F).prob (fun z => P z.2 z.1) := by
  rw [prob_E,prob_E,copies,E_joint,E_joint]
  exact Heat.E_swap ν F (fun x y => if P x y then 1 else 0)

theorem copies_fst (P : Ω → Prop) :
    (copies ν F).prob (fun z => P z.1) = ν.prob P := by
  rw [prob_E,copies,E_joint,prob_E]
  refine ν.E_congr fun x _ => ?_
  by_cases hx : P x <;> simp [hx]

theorem copies_or (P : Ω → Ω → Prop) :
    (copies ν F).prob (fun z => P z.1 z.2 ∨ P z.2 z.1) ≤
      2 * (copies ν F).prob (fun z => P z.1 z.2) := by
  refine (prob_or _ _ _).trans ?_
  rw [← copies_swap ν F P,two_mul]

theorem select (P : Ω → Ω → Prop) :
    ∃ f : R → Ω, ν.prob (fun x => P x (f (F x))) ≤
      (copies ν F).prob (fun z => P z.1 z.2) := by
  have hn : Nonempty Ω := ⟨ν.exists_pos.choose⟩
  let law (r) := ν.condition (fun x => F x = r)
  let cost (r : R) (y : Ω) := (law r).prob fun x => P x y
  have hm (r : R) : ∃ y, ∀ z, cost r y ≤ cost r z := by
    obtain ⟨y,_,hy⟩ := exists_min_image univ (cost r) univ_nonempty
    exact ⟨y,fun z => hy z (mem_univ _)⟩
  choose f hf using hm
  refine ⟨f,?_⟩
  rw [prob_E,← E_posterior ν F, copies_swap ν F P,prob_E,copies,E_joint]
  refine ν.E_mono fun x hx => ?_
  have hh : (posterior ν F x).prob (fun y => P y (f (F x))) ≤
      (posterior ν F x).prob (fun y => P y x) := hf _ _
  rw [prob_E,prob_E] at hh
  refine le_trans ?_ (hh.trans_eq ?_)
  · exact le_of_eq ((posterior ν F x).E_congr fun y hy => by
      rw [((posterior_pos_iff ν F hx y).mp hy).2])
  · exact (posterior ν F x).E_congr fun y _ => by by_cases h : P y x <;> simp [h]

end LogRank.LocalRecord
