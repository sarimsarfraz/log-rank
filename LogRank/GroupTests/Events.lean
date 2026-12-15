module

public import LogRank.GroupTests.Proposal
public import LogRank.TensorTest

/-! All edges use the same sample of vertex tests. A finite union bound
starts the retained event with every stored scalar nonzero. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupTests

open GroupEntropy GroupFusion Parent Fusion TensorTest

/-- A uniform starting index and radius for every subset of the
finite vertex type, independently of the group and all dimensions. -/
theorem uniform_tests (V : Type) [Fintype V] [DecidableEq V] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ u : ℝ, 0 < u ∧ ∀ n, N ≤ n →
    ∀ {G A : Type} [Group G] [Fintype G] [Fintype A]
      (P : Table G A) (w : V → A) (S : Finset V), Good (edge (tests P n w) S) (u ^ 2) ε := by
  obtain ⟨N, _, δ, hδ, h⟩ := finite_tensor_tests (Fintype.card V) ε hε
  refine ⟨N, Real.sqrt δ, Real.sqrt_pos_of_pos hδ, ?_⟩
  intro n hn G A _ _ _ P w S
  rw [Real.sq_sqrt hδ.le]
  apply edge_good
  exact h n hn S (fun i => P.Coords (w i)) (by rw [Fintype.card_coe]; exact card_le_univ _)

private lemma all_nonzero {B R : Type} [Fintype B] {p : B → ℝ} (hp : IsLaw p)
    (F : Finset R) (X : R → B → ℂ) {ε : ℝ}
    (h : ∀ e ∈ F, avg p (fun ω => mark (X e ω = 0)) ≤ ε) :
    1 - F.card * ε ≤ avg p (fun ω => mark (∀ e ∈ F, X e ω ≠ 0)) := by
  have hcover (ω : B) :
      1 ≤ mark (∀ e ∈ F, X e ω ≠ 0) + ∑ e ∈ F, mark (X e ω = 0) := by
    by_cases hs : ∀ e ∈ F, X e ω ≠ 0
    · rw [mark_true hs]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mark_nonneg _)
    rw [mark_false hs, zero_add]
    push Not at hs
    obtain ⟨e, he, hz⟩ := hs
    exact (mark_true hz).symm.le.trans (single_le_sum (fun i _ => mark_nonneg (X i ω = 0)) he)
  have he := avg_mono hp hcover
  rw [avg_const hp, avg_add] at he
  have hb : avg p (fun ω => ∑ e ∈ F, mark (X e ω = 0)) ≤ F.card * ε := by
    rw [avg]
    simp only [mul_sum]
    rw [sum_comm]
    exact (sum_le_sum h).trans_eq (by simp)
  linarith only [he, hb]

variable {G A V R : Type} [Group G] [Fintype G] [Fintype A] [Fintype V] [DecidableEq V]
  {P : Table G A} {p : A → ℝ} {H : Subgroup G} {a : A}
  {w : V → A} {S : Finset V} (D : Data P p) {n : ℕ} {u ε : ℝ}

lemma scalar_zero (hr : Realized P H w S a) (ha : p a ≠ 0)
    (ht : Good (edge (tests P n w) S) (u ^ 2) ε) :
    avg (family (tests P n w)).p (fun ω => mark (scalar D n H w S a ω = 0)) ≤ ε := by
  have hv : energy (placed P H w S a (D.T a)).ofLp = 1 := by
    rw [energy, ← EuclideanSpace.norm_sq_eq, hr.placed_norm, D.unit a ha, one_pow]
  have hs := ht.small ℂ _ (hv.symm ▸ zero_lt_one : 0 < energy (placed P H w S a (D.T a)).ofLp)
  rw [hv, mul_one] at hs
  refine (avg_mono (family (tests P n w)).law ?_).trans hs
  intro ω
  apply mark_mono
  intro h
  change ‖scalar D n H w S a ω‖ ^ 2 ≤ _
  rw [h, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  exact sq_nonneg _

lemma initial (F : Finset R) (s : R → Finset V) (g : R → A)
    (hr : ∀ e ∈ F, Realized P H w (s e) (g e)) (hg : ∀ e ∈ F, p (g e) ≠ 0)
    (ht : ∀ S, Good (edge (tests P n w) S) (u ^ 2) ε) :
    1 - F.card * ε ≤ avg (family (tests P n w)).p
      (fun ω => mark (∀ e ∈ F, scalar D n H w (s e) (g e) ω ≠ 0)) :=
  all_nonzero (family (tests P n w)).law F (fun e => scalar D n H w (s e) (g e))
    (fun e he => scalar_zero D (hr e he) (hg e he) (ht _))

lemma changed_factors {x y z w : ℂ} (h : Changed (x * y) (z * w)) :
    1 ≤ ‖phase x * phase y - phase z * phase w‖ := by
  rw [← phase_mul (left_ne_zero_of_mul h.1) (right_ne_zero_of_mul h.1),
    ← phase_mul (left_ne_zero_of_mul h.2.1) (right_ne_zero_of_mul h.2.1)]
  exact h.2.2

end LogRank.GroupTests
