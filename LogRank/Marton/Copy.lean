module
public import LogRank.Marton.Pair
public import LogRank.Marton.Submod

/-! Conditionally independent copies sharing the same observation. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {Ω A B C : Type} [Fintype Ω] [Fintype B] [Fintype C] (μ : Law Ω) (F : Ω → A)

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The law of two independent samples from one random fiber. -/
def copies : Law (Ω × Ω) := μ.joint (posterior μ F)

theorem copies_pos {x : Ω × Ω} (hx : 0 < copies μ F x) :
    0 < μ x.1 ∧ 0 < μ x.2 ∧ F x.2 = F x.1 := by
  have h := pos_of_mul_pos_left hx ((posterior μ F x.1).nn x.2)
  exact ⟨h,(posterior_pos_iff μ F h x.2).mp (pos_of_mul_pos_right hx (μ.nn x.1))⟩

theorem copies_fst (X : Ω → B) :
    (copies μ F).push (fun t => X t.1) = μ.push X := by
  apply ext_E
  intro f
  simp only [copies,E_push,E_joint,E_const]

theorem copies_snd (X : Ω → B) :
    (copies μ F).push (fun t => X t.2) = μ.push X := by
  apply ext_E
  intro f
  simp only [copies,E_push,E_joint,E_posterior]

variable [Fintype A]

theorem copies_fiber {x : Ω × Ω} (hx : 0 < copies μ F x) :
    posterior (copies μ F) (fun t => F t.1) x =
      (posterior μ F x.1).pair (posterior μ F x.1) := by
  have h := (copies_pos μ F hx).1
  ext y
  rw [posterior_apply _ _ hx,← push_eq_prob,copies_fst,push_eq_prob,pair_apply,
    posterior_apply _ _ h,div_mul_eq_mul_div]
  by_cases he : F y.1 = F x.1
  · rw [ite_eq_left he,ite_eq_left he,copies,joint_apply,posterior_eq μ F he]
  rw [ite_eq_right he,ite_eq_right he,zero_mul]

/-- Expected entropy on the product of two copies of the observed fiber. -/
theorem copies_condH (X : Ω × Ω → B) :
    condH (copies μ F) (fun t => F t.1) X =
      μ.E (fun x => (((posterior μ F x).pair (posterior μ F x)).push X).H) := by
  rw [condH_eq]
  refine ((copies μ F).E_congr (g := fun x =>
    (((posterior μ F x.1).pair (posterior μ F x.1)).push X).H) ?_).trans ?_
  · intro x hx
    rw [copies_fiber μ F hx]
  simp only [copies,E_joint,E_const]

theorem copies_pair (X : Ω → B) (Y : Ω → C) :
    ((copies μ F).push (fun t => (F t.1,X t.1,Y t.2))).H =
      (μ.push F).H + (condH μ F X + condH μ F Y) := by
  rw [chain (copies μ F) (fun t => F t.1) (fun t => (X t.1,Y t.2)),copies_fst,
    copies_condH,condH_eq,condH_eq]
  simp only [push_pair,H_pair,E_add]

theorem copies_sum (X Y : Ω → G) :
    condH (copies μ F) (fun t => F t.1) (fun t => X t.1 + Y t.2) =
      μ.E (fun x => ((posterior μ F x).push X ⊛ (posterior μ F x).push Y).H) := by
  rw [copies_condH]
  simp only [push_sum]

end LogRank.Marton
