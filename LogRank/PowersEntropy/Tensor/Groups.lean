module
public import LogRank.PowersEntropy.Tensor.Bundle

/-!
# Regrouping tensor slots by an arbitrary assignment to independent inputs

An assignment need not be surjective. An unused input accounts for a
zero-fold tensor power, with entropy zero.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {I J ι X : Type}

abbrev Fiber (part : I → J) (j : J) := { i // part i = j }

def groupSlots (part : I → J) (ι : Type) :
    (I → ι) ≃ (∀ j, Fiber part j → ι) where
  toFun x _ i := x i
  invFun f i := f (part i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext j i
    rcases i with ⟨i,rfl⟩
    rfl

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype ι] [Fintype X]

omit [DecidableEq I] [Fintype ι] in
lemma groupSlots_product (part : I → J) (v : I → ι → ℝ) (a : I → ι) :
    tensorVec v a =
      productVec (fun j => tensorVec (fun i : Fiber part j => v i)) (groupSlots part ι a) :=
  (Fintype.prod_fiberwise part (fun i => v i (a i))).symm

namespace Ensemble

variable (e : Ensemble X ι) (part : I → J)

def groups : Ensemble (J → X) (I → ι) where
  μ := e.μ.samples J
  s x := tensorVec (fun i => e.s (x (part i)))
  unit x hx := by
    rw [tensorVec_dot]
    exact prod_eq_one fun i _ => e.unit _ (Law.tensor_pos (fun _ => e.μ) hx (part i))

def bundle : Bundle e.μ (fun j => Fiber part j → ι) where
  v j := (e.copies (Fiber part j)).s
  unit j := (e.copies (Fiber part j)).unit

lemma common_pull :
    (e.copies I).state = (e.bundle part).common.state.pull (groupSlots part ι) := by
  apply state_pull (e.copies I) (e.bundle part).common (groupSlots part ι) rfl
  intro x a
  exact groupSlots_product part (fun _ => e.s x) a

lemma groups_pull :
    (e.groups part).state = (e.bundle part).independent.state.pull (groupSlots part ι) := by
  apply state_pull (e.groups part) (e.bundle part).independent (groupSlots part ι) rfl
  intro x a
  refine (groupSlots_product part (fun i => e.s (x (part i))) a).trans ?_
  refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  change e.s (x (part i)) (a i) = e.s (x j) (a i)
  rw [i.property]

lemma groups_ac : (e.copies I).state.AC (e.groups part).state := by
  rw [e.common_pull part,e.groups_pull]
  exact State.pull_ac _ _ _ (e.bundle part).ac

variable [DecidableEq ι]

lemma groups_H : (e.groups part).state.H = ∑ j, e.H (Fintype.card (Fiber part j)) := by
  rw [e.groups_pull,State.pull_H,Bundle.independent_H]
  exact sum_congr rfl fun j _ => e.H_copies (Fiber part j)

lemma groups_rel : (e.copies I).state.rel (e.groups part).state =
    (∑ j, e.H (Fintype.card (Fiber part j))) - e.H (Fintype.card I) := by
  rw [← e.groups_H part,← e.H_copies I,e.common_pull part,e.groups_pull,
    State.pull_rel,State.pull_H,State.pull_H,Bundle.rel_eq]

lemma H_zero : e.H 0 = 0 := by
  have h := (e.ρ 0).H_le_log_rank
  have hr := Matrix.rank_le_card_width (e.ρ 0).A
  have hs : (e.ρ 0).A.rank = 1 := by
    exact Nat.le_antisymm (by simpa using hr) (e.ρ 0).rank_pos
  rw [hs,Nat.cast_one,log_one] at h
  exact le_antisymm h (e.ρ 0).H_nonneg

lemma H_one : e.H 1 = e.state.H := by
  let f := Equiv.funUnique (Fin 1) ι
  have he : e.ρ 1 = e.state.pull f := by
    apply state_pull (e.copies (Fin 1)) e f rfl
    intro x a
    change (∏ i, e.s x (a i)) = _
    rw [Fin.prod_univ_one]
    rfl
  rw [H,he,State.pull_H]

end Ensemble
end LogRank.PowersEntropy
