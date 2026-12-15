module
public import LogRank.Fractional.Experiment

/-!
# Extending the rank bound from good patterns

Given a column y, choose the test length using p, the probability that
a rectangle includes y. The probability that all n rectangles include
y and miss a specified row is at most (p−δ)^n. A union bound then pays
for every basis row and the one row being expanded.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Rectangles
open Finset Matrix Entropy Entropy.Law Stretched
open scoped Classical
variable {Ω X Y : Type} [Fintype Ω] [Fintype Y] {K : Type*} [Field K]
  (μ : Law Ω) (D : Rectangles Ω X Y) (M : Matrix X Y K) {δ η : ℝ} {r t Q : ℕ}

lemma select_test (hp : Parameters δ r t Q η) (h : D.Covers μ δ)
    (u : Fin t → Ω) (x : X)
    (hu : ∀ n ≤ Q, (μ.samples (Fin n)).prob (D.miss M u x) < η)
    (S : Finset X) (hs : S.card ≤ r*t + 1) (y : Y) :
    ∃ (n : ℕ) (v : Fin n → Ω), S ⊆ D.rows v ∧ y ∈ D.columns v ∧
      D.test M v ⊆ D.observed u (D.pattern u x) := by
  let p := μ.prob (fun w => y ∈ D.right w)
  have hp₀ : δ ≤ p := (h x y).trans (μ.prob_mono fun _ hw => hw.2)
  have hp' := hp.pos.trans_le hp₀
  obtain ⟨n,hn,hlarge,hsmall⟩ := hp.lengths p hp₀ (μ.prob_le_one _)
  let E (i : X) (v : Fin n → Ω) := ∀ j, y ∈ D.right (v j) ∧ i ∉ D.left (v j)
  have hi (i : X) : (μ.samples (Fin n)).prob (E i) ≤ p^n * (1-δ/p)^n := by
    rw [← mul_pow]
    refine (prob_all μ n (fun w => y ∈ D.right w ∧ i ∉ D.left w)).le.trans ?_
    refine pow_le_pow_left₀ (μ.prob_nn _) ?_ _
    rw [prob_exclude, mul_sub, mul_one, mul_div_cancel₀ _ hp'.ne']
    exact sub_le_sub_left (h i y) _
  have hq : (μ.samples (Fin n)).prob (fun v => ∃ i ∈ S, E i v) ≤ p^n/2 := by
    refine (prob_union_le (μ.samples _) S E (fun i _ => hi i)).trans ?_
    have hs' : (S.card:ℝ) ≤ (r:ℝ)*t + 1 := by exact_mod_cast hs
    have hδ : 0 ≤ 1-δ/p := sub_nonneg.mpr ((div_le_one hp').mpr hp₀)
    have hh := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hs' (pow_nonneg hδ n)).trans hsmall) (pow_nonneg hp'.le n)
    linarith only [hh]
  by_contra hnone
  have ht : p^n ≤ (μ.samples (Fin n)).prob (D.miss M u x) +
      (μ.samples (Fin n)).prob (fun v => ∃ i ∈ S, E i v) := by
    refine le_trans ?_ (prob_or _ _ _)
    refine (prob_all μ n (fun w => y ∈ D.right w)).ge.trans ?_
    refine (μ.samples _).prob_mono fun v hv => ?_
    by_cases hm : D.miss M u x v
    · exact Or.inl hm
    have hf : ¬ S ⊆ D.rows v :=
      fun hh => hnone ⟨n,v,hh,(D.mem_columns _ _).mpr hv,not_not.mp hm⟩
    obtain ⟨i,hS,hI⟩ := not_subset.mp hf
    exact Or.inr ⟨i,hS,fun j => ⟨hv j,fun hh => hI (mem_biUnion.mpr ⟨j,mem_univ _,hh⟩)⟩⟩
  linarith only [hlarge,ht,hq,hu n hn]

variable [Fintype X]

lemma prob_bad (hp : Parameters δ r t Q η) (h : D.Covers μ δ) (hr : D.Bounded M r)
    (x : X) : (μ.samples (Fin t)).prob (fun u => D.Bad M r u x) ≤ 1/2 := by
  let err (u : Fin t → Ω) (n : ℕ) := (μ.samples (Fin n)).prob (D.miss M u x)
  have hnn (u : Fin t → Ω) (n : ℕ) (_ : n ∈ range (Q+1)) : 0 ≤ err u n :=
    prob_nn _ _
  have ht (u : Fin t → Ω) (_ : 0 < μ.samples (Fin t) u) (hb : D.Bad M r u x) :
      η ≤ ∑ n ∈ range (Q+1), err u n := by
    by_contra! he
    apply not_le_of_gt hb
    refine D.fiber_rank M hr u _ (D.select_test μ M hp h u x ?_)
    intro n hn
    exact (single_le_sum (hnn u) (mem_range.mpr (Nat.lt_succ_of_le hn))).trans_lt he
  have he := (prob_markov (μ.samples (Fin t)) (fun u => sum_nonneg (hnn u))
    (fun u => D.Bad M r u x) ht).trans (D.error_sum μ M hp h hr x)
  apply (mul_le_mul_iff_right₀ hp.threshold).mp
  linarith only [he]

lemma E_bad (hp : Parameters δ r t Q η) (h : D.Covers μ δ) (hr : D.Bounded M r)
    (S : Finset X) :
    (μ.samples (Fin t)).E (fun u => ((S.filter (D.Bad M r u)).card:ℝ)) ≤ S.card / 2 := by
  simp_rw [← sum_boole]
  rw [E_sum_finset]
  have he := sum_le_sum (s := S) fun x _ => D.prob_bad μ M hp h hr x
  simp only [prob_E, sum_const, nsmul_eq_mul] at he
  exact he.trans_eq (by ring)

/-- Any parameters satisfying the two elementary sampling inequalities
give a rank bound, regardless of the field or the matrix dimensions. -/
theorem rank_le_of_parameters (hp : Parameters δ r t Q η) (h : D.Covers μ δ)
    (hr : D.Bounded M r) : M.rank ≤ 2 * (2^t * (r*t)) := by
  obtain ⟨S,_,hc,hs⟩ := basis_exists M univ univ
  rw [rankOn_univ] at hc
  have hb : M.rank ≤ rankOn M S univ := by simpa only [rankOn_univ] using hs.rank_le
  let T := 2^t * (r*t)
  let ν := μ.samples (Fin t)
  have hr' : (M.rank:ℝ) ≤ ν.E (fun u => ((S.filter (D.Bad M r u)).card:ℝ)) + (T:ℝ) := by
    rw [← ν.E_const (M.rank:ℝ), ← ν.E_const (T:ℝ), ← E_add]
    refine ν.E_mono fun u _ => ?_
    exact_mod_cast hb.trans (D.rank_partition M r u S)
  have hh := D.E_bad μ M hp h hr S
  rw [hc] at hh
  change (M.rank:ℝ) ≤ (μ.samples (Fin t)).E _ + (T:ℝ) at hr'
  have he : (M.rank:ℝ) ≤ 2 * (T:ℝ) := by linarith only [hr',hh]
  exact_mod_cast he

end LogRank.Fractional.Rectangles
