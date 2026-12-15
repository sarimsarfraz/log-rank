module
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Forall2
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# A fixed network for alternating permutations

The list of layers is chosen before the target permutation. Each
layer consists of disjoint blocks, and each local switch may realize
any even permutation supported in its block. Products use the usual
permutation convention, with the rightmost factor acting first.
-/

@[expose] public section
namespace LogRank.PermutationNetwork

open Equiv

def layer {X : Type} [Fintype X] [DecidableEq X] (B : List (Finset X)) (τ : Perm X) : Prop :=
  ∃ p : List (Perm X), List.Forall₂ (fun b w => w.sign = 1 ∧ w.support ⊆ b) B p ∧ p.prod = τ

def Network : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X], 5 ≤ Fintype.card X →
    ∃ L : List (List (Finset X)), L.length ≤ 16 * Nat.clog 2 (Fintype.card X) ∧
      (∀ B ∈ L, B.Pairwise Disjoint ∧ ∀ b ∈ B, 5 ≤ b.card ∧ b.card ≤ 10) ∧
      ∀ σ : Perm X, σ.sign = 1 →
        ∃ π : List (Perm X), List.Forall₂ layer L π ∧ π.prod = σ

end LogRank.PermutationNetwork
