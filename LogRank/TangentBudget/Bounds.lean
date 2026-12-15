module

public import LogRank.TangentBudget.Spec

/-!
# Pointwise and summed bounds at every trial prefix
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B U J : ℕ}

/-- A pointwise envelope gives both a bound on the sum of energies and a
bound on the sum of norms. The latter permits separate grade estimates. -/
lemma sum_envelope {n : ℕ} {f : ℕ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hf : ∀ j, 0 ≤ f j) (hm : ∀ j ≤ n, f j ≤ f n)
    (he : ((n:ℝ)+1)^2 * f n ≤ H^2) :
    (∑ i : Fin (n+1), f i) ≤ H^2 ∧ (∑ i : Fin (n+1), √(f i)) ≤ H := by
  have hc : ((n:ℝ)+1)*√(f n) ≤ H := by
    apply le_of_sq_le_sq _ hH
    rwa [mul_pow,sq_sqrt (hf _)]
  constructor
  · calc
      _ ≤ ∑ _ : Fin (n+1), f n := sum_le_sum fun i _ => hm i (by omega)
      _ = ((n:ℝ)+1)*f n := by simp
      _ ≤ ((n:ℝ)+1)^2 * f n :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) (by decide)) (hf _)
      _ ≤ _ := he
  calc
    _ ≤ ∑ _ : Fin (n+1), √(f n) :=
      sum_le_sum fun i _ => sqrt_le_sqrt (hm i (by omega))
    _ = ((n:ℝ)+1)*√(f n) := by simp
    _ ≤ _ := hc

namespace Checks

variable (q : Checks p K C₀ C D L₀ L B U J)
include q

lemma s_pos : 0 < p.s := by
  have hh := q.h_ge
  have ht := q.T_pos
  exact div_pos (by linarith) (by positivity)

lemma s_le : p.s ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr q.T_pos)).mpr q.h_le

lemma C₃_ge : 1 ≤ p.C₃ := by
  have h := q.G_ge
  apply one_le_pow₀
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp)) (one_le_pow₀ (by norm_num))) h

lemma err_pos : 0 < p.err := by
  have h := q.s_pos
  unfold Plan.err
  positivity

lemma a_ge (l j : ℕ) : 4 ≤ p.a l j :=
  le_mul_of_one_le_right (by norm_num)
    (curve_one (mul_nonneg q.s_pos.le (sq_nonneg _)) _ _)

lemma a_nonneg (l j : ℕ) : 0 ≤ p.a l j := (show (0:ℝ) ≤ 4 by norm_num).trans (q.a_ge _ _)

omit q in
lemma a_initial (p : Plan) (j : ℕ) : p.a 0 j = 4 := by simp [Plan.a,curve]

omit q in
lemma a_bottom (p : Plan) (l : ℕ) : p.a l 0 = 4 := by simp [Plan.a,curve]

lemma a_step (l j : ℕ) :
    p.a l (j+1) + p.s*p.G^2*p.a l j ≤ p.a (l+1) (j+1) := by
  have h := curve_step (mul_nonneg q.s_pos.le (sq_nonneg p.G)) l j
  unfold Plan.a
  linarith only [h]

lemma force_nonneg : 0 ≤ p.s*p.C₃*p.H^4*p.err := by
  have h := q.s_pos
  have h' := q.err_pos
  have h₃ := zero_lt_one.trans_le q.C₃_ge
  positivity

lemma b_nonneg (l k : ℕ) : 0 ≤ p.b l k :=
  forced_nonneg (mul_nonneg q.s_pos.le (zero_le_one.trans q.C₃_ge)) q.force_nonneg _ _

omit q in
lemma b_initial (p : Plan) (k : ℕ) : p.b 0 k = 0 := forced_zero _ _ _

omit q in
lemma b_bottom (p : Plan) (l : ℕ) : p.b l 0 + p.s*p.C₃*p.H^4*p.err = p.b (l+1) 0 :=
  forced_bottom _ _ _

lemma b_step (l k : ℕ) :
    p.b l (k+1) + p.s*p.C₃*p.b l k + p.s*p.C₃*p.H^4*p.err ≤ p.b (l+1) (k+1) :=
  forced_step (mul_nonneg q.s_pos.le (zero_le_one.trans q.C₃_ge)) q.force_nonneg _ _

lemma a_mono {l u j i : ℕ} (hl : l ≤ u) (hj : j ≤ i) : p.a l j ≤ p.a u i :=
  mul_le_mul_of_nonneg_left (curve_mono (mul_nonneg q.s_pos.le (sq_nonneg _)) hl hj)
    (by norm_num)

lemma b_mono {l u j i : ℕ} (hl : l ≤ u) (hj : j ≤ i) : p.b l j ≤ p.b u i :=
  forced_mono (mul_nonneg q.s_pos.le (zero_le_one.trans q.C₃_ge)) q.force_nonneg hl hj

lemma a_le {l j : ℕ} (hl : l ≤ p.N*p.T) (hj : j ≤ p.n) : p.a l j ≤ p.H^2 :=
  (q.a_mono hl hj).trans ((le_mul_of_one_le_left (q.a_nonneg _ _)
    (one_le_pow₀ (by simp))).trans q.coefficient)

lemma b_le {l k : ℕ} (hl : l ≤ p.N*p.T) (hk : k ≤ 2*p.n) : p.b l k ≤ p.ζ^2 :=
  (q.b_mono hl hk).trans ((le_mul_of_one_le_left (q.b_nonneg _ _)
    (one_le_pow₀ (by simp))).trans q.product)

lemma a_bounds {l : ℕ} (hl : l ≤ p.N*p.T) :
    (∑ i : Fin (p.n+1), p.a l i) ≤ p.H^2 ∧ (∑ i : Fin (p.n+1), √(p.a l i)) ≤ p.H :=
  sum_envelope ((by norm_num : (0:ℝ) ≤ 2).trans q.H_ge) (q.a_nonneg l)
    (fun _ hj => q.a_mono le_rfl hj)
    ((mul_le_mul_of_nonneg_left (q.a_mono hl le_rfl) (sq_nonneg _)).trans q.coefficient)

lemma b_bounds {l : ℕ} (hl : l ≤ p.N*p.T) :
    (∑ i : Fin (2*p.n+1), p.b l i) ≤ p.ζ^2 ∧
      (∑ i : Fin (2*p.n+1), √(p.b l i)) ≤ p.ζ := by
  refine sum_envelope q.ζ_pos.le (q.b_nonneg l) (fun _ hj => q.b_mono le_rfl hj) ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left (q.b_mono hl le_rfl) (sq_nonneg _)).trans q.product

lemma a_total {l : ℕ} (hl : l ≤ p.N*p.T) : (∑ i : Fin (p.n+1), p.a l i) ≤ p.H^2 :=
  (q.a_bounds hl).1

lemma b_total {l : ℕ} (hl : l ≤ p.N*p.T) : (∑ i : Fin (2*p.n+1), p.b l i) ≤ p.ζ^2 :=
  (q.b_bounds hl).1

lemma a_sum {l : ℕ} (hl : l ≤ p.N*p.T) : (∑ i : Fin (p.n+1), √(p.a l i)) ≤ p.H :=
  (q.a_bounds hl).2

lemma b_sum {l : ℕ} (hl : l ≤ p.N*p.T) : (∑ i : Fin (2*p.n+1), √(p.b l i)) ≤ p.ζ :=
  (q.b_bounds hl).2

end Checks

end LogRank.TangentBudget
