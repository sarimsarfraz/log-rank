module
public import LogRank.Marton.Chain

/-! Conditional independence on a product of observed fibers. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {Ω Λ A B C D E : Type} [Fintype Ω] [Fintype Λ] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] [Fintype E]

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem push_fst (μ : Law Ω) (ν : Law Λ) (F : Ω → A) :
    (μ.pair ν).push (fun x => F x.1) = μ.push F := by
  apply ext_E
  intro f
  simp only [E_push,E_pair,E_const]

theorem push_snd (μ : Law Ω) (ν : Law Λ) (F : Λ → A) :
    (μ.pair ν).push (fun x => F x.2) = ν.push F := by
  apply ext_E
  intro f
  simp only [E_push,E_pair,E_const]

theorem push_pair (μ : Law Ω) (ν : Law Λ) (F : Ω → A) (Z : Λ → B) :
    (μ.pair ν).push (fun x => (F x.1,Z x.2)) = (μ.push F).pair (ν.push Z) := by
  apply ext_E
  intro f
  simp only [E_push,E_pair]

theorem push_sum (μ : Law Ω) (ν : Law Λ) (X : Ω → G) (Y : Λ → G) :
    (μ.pair ν).push (fun x => X x.1 + Y x.2) = μ.push X ⊛ ν.push Y := by
  apply ext_E
  intro f
  simp only [E_push,E_pair,E_conv]

theorem pair_pos (μ : Law Ω) (ν : Law Λ) {x : Ω × Λ} (hx : 0 < μ.pair ν x) :
    0 < μ x.1 ∧ 0 < ν x.2 :=
  ⟨pos_of_mul_pos_left hx (ν.nn _),pos_of_mul_pos_right hx (μ.nn _)⟩

theorem posterior_pair (μ : Law Ω) (ν : Law Λ) (F : Ω → A) (Z : Λ → B)
    {x : Ω × Λ} (hx : 0 < μ.pair ν x) :
    posterior (μ.pair ν) (fun t => (F t.1,Z t.2)) x =
      (posterior μ F x.1).pair (posterior ν Z x.2) := by
  obtain ⟨h₁,h₂⟩ := pair_pos μ ν hx
  ext y
  rw [posterior_apply _ _ hx,← push_eq_prob,push_pair,pair_apply,pair_apply,pair_apply,
    posterior_apply _ _ h₁,posterior_apply _ _ h₂,push_eq_prob,push_eq_prob]
  simp only [Prod.mk.injEq,ite_and,div_mul_div_comm,ite_mul,mul_ite,mul_zero,zero_mul]
  split_ifs <;> rfl

theorem condH_fst (μ : Law Ω) (ν : Law Λ) (F : Ω → A) (Z : Λ → B) (X : Ω → C) :
    condH (μ.pair ν) (fun t => (F t.1,Z t.2)) (fun t => X t.1) = condH μ F X := by
  rw [condH_eq,condH_eq]
  refine ((μ.pair ν).E_congr (g := fun x => ((posterior μ F x.1).push X).H) ?_).trans ?_
  · intro x hx
    rw [posterior_pair _ _ _ _ hx,push_fst]
  simp only [E_pair,E_const]

theorem condH_snd (μ : Law Ω) (ν : Law Λ) (F : Ω → A) (Z : Λ → B) (Y : Λ → C) :
    condH (μ.pair ν) (fun t => (F t.1,Z t.2)) (fun t => Y t.2) = condH ν Z Y := by
  rw [condH_eq,condH_eq]
  refine ((μ.pair ν).E_congr (g := fun x => ((posterior ν Z x.2).push Y).H) ?_).trans ?_
  · intro x hx
    rw [posterior_pair _ _ _ _ hx,push_snd]
  simp only [E_pair,E_const]

end LogRank.Marton
