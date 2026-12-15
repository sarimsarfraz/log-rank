module

public import LogRank.ScaleIteration.Pass
public import LogRank.ScaleTerminal.Scaled

/-!
# Recovering the original family from the two normalized stacks
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleIteration
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel ScaleAlgebra
open MvPolynomial Finset Matrix ScaleFock ScaleTerminal
open scoped Classical Matrix Kronecker

open Function

variable {X W I J : Type} [Fintype X] [Fintype W] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {F : Collection X} {p : ℕ}
variable {U : I → Type} {V : J → Type} [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]

lemma scale_formal (A : Matrix (∀ j, V j) (∀ i, U i) ℝ) (r : ℝ)
    (u : ∀ i, U i → MvPolynomial W ℝ) (v : ∀ j, V j → MvPolynomial W ℝ) :
    formalTest A (fun i => r • u i) (fun j => r • v j) =
      r^(Fintype.card I + Fintype.card J) * formalTest A u v := by
  simp only [formalTest,Pi.smul_apply,MvPolynomial.smul_eq_C_mul,prod_mul_distrib,
    prod_const,card_univ,← map_pow,inner_scale_left,inner_scale_right,Finset.mul_sum,pow_add]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {b : Pass} (T : Tape X F.Z p)

def select (k : ℕ) (i : F.L) : T.Tag :=
  if k < F.level i then none else some none

omit [Fintype X] in
lemma selected (k : ℕ) (i : F.L) : T.permitted k i (select T k i) := by
  unfold select
  split
  next h => exact Or.inl h
  exact Or.inr rfl

def unstack (b : Pass) (P : T.Form W) : F.Form W :=
  fun i => b.W • T.predicted P i (select T b.mid i)

omit [Fintype X] in
lemma unstack_real (b : Pass) (i : F.L) (x : X) :
    F.u i x = b.W • T.observed (F.high b.mid b.W) (F.retained b.mid b.W)
      i (select T b.mid i) x := by
  have hw : 0 < b.W := (by norm_num : (0:ℝ) < 2).trans_le b.hw
  funext z
  by_cases hi : b.mid < F.level i
  · simp [Tape.observed,select,hi,Tape.apply,Collection.high,joinVec,
      mul_inv_cancel_left₀ hw.ne']
  simp [Tape.observed,select,hi,Tape.apply,Tape.recorded,Collection.retained,
    joinVec,le_of_not_gt hi,mul_inv_cancel_left₀ hw.ne']

omit [Fintype X] [Fintype W] in
lemma unstack_degree {P : T.Form W} (h : T.Degree P b.mid) (i : F.L) (z : F.U i) :
    (unstack T b P i z).totalDegree ≤ F.weight i := by
  rw [unstack,Pi.smul_apply,MvPolynomial.smul_eq_C_mul]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add,select]
  split
  next hi => exact h.active i hi z
  next hi => exact h.retained i (le_of_not_gt hi) z

lemma unstack_compare {μ : Law X} {P : T.Form W} (hr : b.Ready replacementCheck)
    (hv : F.Valid μ b.s.T b.n b.W)
    (h : T.Compare μ (F.high b.mid b.W) (F.retained b.mid b.W) P b.mid b.m (tolerance b b.n)) :
    F.Compare μ (unstack T b P) b.m b.δ := by
  intro I J _ _ _ _ a c hm A hA
  let s := fun i => select T b.mid (a i)
  let t := fun j => select T b.mid (c j)
  have he := h a c hm s t (fun i => selected T b.mid (a i))
    (fun j => selected T b.mid (c j)) A hA
  have hh := (Nat.add_le_add (card_budget hv a) (card_budget hv c)).trans hm
  have hw : 0 ≤ b.W := (by norm_num : (0:ℝ) ≤ 2).trans b.hw
  have h₁ (i : I) : F.u (a i) = fun x => b.W •
      T.observed (F.high b.mid b.W) (F.retained b.mid b.W) (a i) (s i) x :=
    funext (unstack_real T b (a i))
  have h₂ (j : J) : F.u (c j) = fun x => b.W •
      T.observed (F.high b.mid b.W) (F.retained b.mid b.W) (c j) (t j) x :=
    funext (unstack_real T b (c j))
  simp only [h₁,h₂,unstack]
  rw [scale_test,scale_formal,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hw _)]
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg hw _)).trans (tolerance_scale hr hh)

end LogRank.ScaleIteration
