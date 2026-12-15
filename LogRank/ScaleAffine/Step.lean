module

public import LogRank.ScaleAffine.Correction
public import LogRank.ScaleAffine.Loss

/-!
# Removing one high position by the real and formal Stein identities
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

open Function

structure Setup (D X V W Z : Type) [Fintype X] [Fintype V] [Fintype W] [Fintype Z] where
  N : Noise X V
  guard : Guard D V Z
  ν : Law X
  H : Fields D V X Z
  P : Formal D V W Z
  m : ℕ
  B : ℝ
  b : ℝ
  δ : ℝ
  ε : ℝ
  ω : ℝ
  hb : 1 ≤ b
  hb' : b ≤ B
  hd : 0 ≤ δ
  he : 0 ≤ ε
  hw : 0 ≤ ω
  hw' : ω ≤ 1
  res : Bdd N.μ N.r 1
  fit : Bdd N.μ N.w 2
  bound : Bounded ν H B
  correction : N.Δ.trace ≤ 2*ω
  stein : Stein N.μ ν H N.r N.w b m ε
  init : comparison guard ν H P m .F δ

namespace Setup

variable {D X V W Z : Type} [Fintype X] [Fintype V] [Fintype W] [Fintype Z]
  (s : Setup D X V W Z) {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  {A : Matrix (J → Z) (I → Z) ℝ} {f : I → Role D V} {g : J → Role D V}

def err (n : ℕ) := budget s.m s.B s.δ s.ε s.ω n

lemma err_ge (n : ℕ) : s.δ + s.ε + s.ω ≤ s.err n :=
  budget_base s.m n s.bound.size s.hd s.he s.hw

lemma err_nn (n : ℕ) : 0 ≤ s.err n :=
  (add_nonneg (add_nonneg s.hd s.he) s.hw).trans (s.err_ge n)

def high (t : Role D V) := t = .F

def Controls (n : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix (J → Z) (I → Z) ℝ} {f : I → Role D V} {g : J → Role D V},
    Allowed s.guard s.m A f g → tally high f + tally high g ≤ n →
      |observed s.ν s.H A f g - s.N.mixed s.P s.b A f g| ≤ s.err n

lemma each (ih : s.Controls n) (ha : Allowed s.guard s.m A f g)
    (hn : tally high f + tally high g ≤ n+1) {i : I} (hi : f i = .F)
    {j : J} (hj : (g j).active) :
    |s.N.terms (g j) (realPair s.ν s.H A f g i j) -
      (s.N.terms (g j) (s.N.paired s.P s.b A f g i j) +
        s.N.charge (g j) (s.N.paired s.P s.b A f g i j))| ≤ 7*s.err n := by
  have hi' : (f i).active := by rw [hi]; trivial
  have hc : high (f i) := hi
  have hk (x : V → ℝ) : ¬ high (.fixed x : Role D V) := by simp [high]
  refine Noise.contraction_bound s.res s.fit s.correction s.hw' (s.err_nn n)
    (pow_nonneg (zero_le_one.trans s.bound.size) _)
    (budget_term s.m n s.bound.size s.hd s.he s.hw) (s.N.paired_resolves _ _ _ _ _ i j)
    (realPair_scale _ _ _ _ _ _ _) ?_ ?_ (g j)
  · intro x y hx hy
    exact s.bound.observed (ha.both hi' hj hx hy)
  intro x y hx hy
  refine ih (ha.both hi' hj hx hy) ?_
  exact Nat.le_of_lt_succ ((Nat.add_lt_add_of_lt_of_le (tally_update_lt hc (hk x))
    (tally_update_le (hk y) g j)).trans_le hn)

lemma total (ih : s.Controls n) (ha : Allowed s.guard s.m A f g)
    (hn : tally high f + tally high g ≤ n+1) {i : I} (hi : f i = .F) :
    |(∑ j with (g j).active, s.N.terms (g j) (realPair s.ν s.H A f g i j)) -
      (∑ j with (g j).active, (s.N.terms (g j) (s.N.paired s.P s.b A f g i j) +
        s.N.charge (g j) (s.N.paired s.P s.b A f g i j)))| ≤ s.m * (7*s.err n) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj =>
    s.each ih ha hn hi (j := j) (mem_filter.mp hj).2).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_)
    (mul_nonneg (by norm_num) (s.err_nn n))
  exact (card_le_univ _).trans ((Nat.le_add_left _ _).trans ha.len)

lemma lower (ih : s.Controls n) (ha : Allowed s.guard s.m A f g)
    (hn : tally high f + tally high g ≤ n+1) {i : I} (hi : f i = .F) :
    |observed s.ν s.H A f g - s.N.mixed s.P s.b A f g| ≤ s.err (n+1) := by
  have hh := s.stein ha.len f g ha.validL ha.validR A ha.small i hi
  have ht := s.N.identity s.P s.b A f g hi
  have hε : s.ε ≤ s.err n := by linarith only [s.err_ge n,s.hd,s.hw]
  rw [err,budget_next]
  refine accumulate s.bound.size s.hb s.hb' (s.err_nn n) hε hh ht ?_ (s.total ih ha hn hi)
  have hi' : (f i).active := by rw [hi]; trivial
  refine ih (ha.change hi' (t := .G) trivial) ?_
  have hk : ¬ high (.G : Role D V) := by simp [high]
  exact Nat.le_of_lt_succ ((Nat.add_lt_add_right (tally_update_lt
    (show high (f i) from hi) hk) (tally high g)).trans_le hn)

end Setup
end LogRank.ScaleAffine
