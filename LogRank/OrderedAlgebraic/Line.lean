module

public import LogRank.OrderedAlgebraic.Test
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Line interpolation for the translation stabilizer
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

open Polynomial

/-- Restricting any coordinate to an affine line gives this univariate polynomial. -/
def onLine (z v : V) (q : Axis V t) : Polynomial ℝ :=
  ∏ i, (C ((q i).1 z + (q i).2) + C ((q i).1 v) * Polynomial.X)

lemma onLine_eval (z v : V) (q : Axis V t) (a : ℝ) :
    eval a (onLine z v q) = lift t (z+a • v) q := by
  unfold onLine lift
  rw [eval_prod]
  refine prod_congr rfl fun i _ => ?_
  simp only [eval_add,eval_C,eval_mul,eval_X,map_add,map_smul,smul_eq_mul]
  ring

lemma onLine_degree (z v : V) (q : Axis V t) : (onLine z v q).natDegree ≤ t := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin t, 1 := by
      refine sum_le_sum fun _ _ => natDegree_add_le_of_degree_le (by simp) ?_
      exact (natDegree_C_mul_le _ _).trans (by simp)
    _ = _ := by simp

/-- The same interpolation coefficients work for every coordinate,
even when the ambient space has infinite dimension. -/
theorem interpolate_line (z v : V) (t : ℕ) (a : ℝ) :
    lift t (z+a • v) =
      ∑ i ∈ range (t+1), eval a (Lagrange.basis (range (t+1)) (Nat.cast : ℕ → ℝ) i) •
        lift t (z + (i:ℝ) • v) := by
  ext q
  have hi : Set.InjOn (Nat.cast : ℕ → ℝ) (range (t+1)) := Nat.cast_injective.injOn
  have hd : (onLine z v q).degree < ((range (t+1)).card : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [card_range]
    exact_mod_cast Nat.lt_succ_of_le (onLine_degree z v q)
  have he := congrArg (eval a) (Lagrange.eq_interpolate hi hd)
  rw [Lagrange.interpolate_apply,eval_finsetSum,onLine_eval] at he
  rw [he,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,onLine_eval,Pi.smul_apply,smul_eq_mul,mul_comm]

/-- A forward-invariant set of lifted points contained in a line-free
span can only be invariant under translation by zero. -/
theorem no_shift {x : X} {y : Y} {W : Submodule ℝ (Axis V t → ℝ)}
    (hW : W ≤ pathSpan s t m x y) (hf : LineFree s t m)
    {z v : V} (hz : lift t z ∈ W)
    (ht : ∀ q, lift t q ∈ W → lift t (q+v) ∈ W) : v = 0 := by
  have hn (n : ℕ) : lift t (z + (n:ℝ) • v) ∈ W := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,one_smul,← add_assoc]
      exact ht _ ih
  refine hf x y z v fun a => hW ?_
  rw [interpolate_line]
  exact W.sum_mem fun i _ => W.smul_mem _ (hn i)

#print axioms no_shift

end LogRank.OrderedAlgebraic
