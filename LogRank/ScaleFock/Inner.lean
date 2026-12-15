module

public import LogRank.ScaleFock.Spec
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Orthogonal monomials and the positive Fock inner product
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W : Type} [Fintype W]

lemma factorial_pos (e : W →₀ ℕ) : 0 < factorial e :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun _ _ => (Nat.factorial_pos _).ne')

@[simp] lemma factorial_zero : factorial (0 : W →₀ ℕ) = 1 := by
  simp [factorial]

lemma inner_sum_of_subset (p q : MvPolynomial W ℝ) {s : Finset (W →₀ ℕ)}
    (h : p.support ⊆ s) :
    inner p q = ∑ e ∈ s, (factorial e : ℝ) * p.coeff e * q.coeff e := by
  exact sum_subset h fun _ _ he => by simp [notMem_support_iff.mp he]

lemma inner_comm (p q : MvPolynomial W ℝ) : inner p q = inner q p := by
  rw [inner_sum_of_subset _ _ (subset_union_left (s₂ := q.support)),
    inner_sum_of_subset _ _ (subset_union_right (s₁ := p.support))]
  exact sum_congr rfl fun _ _ => by ring

lemma inner_nonneg (p : MvPolynomial W ℝ) : 0 ≤ inner p p := by
  refine sum_nonneg fun e _ => ?_
  rw [mul_assoc]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

lemma inner_pos {p : MvPolynomial W ℝ} (hp : p ≠ 0) : 0 < inner p p := by
  refine sum_pos (fun e he => ?_) (support_nonempty.mpr hp)
  rw [mul_assoc]
  exact mul_pos (Nat.cast_pos.mpr (factorial_pos e))
    (mul_self_pos.mpr (mem_support_iff.mp he))

@[simp] lemma inner_zero (p : MvPolynomial W ℝ) : inner 0 p = 0 := by
  simp [inner]

@[simp] lemma inner_zero_right (p : MvPolynomial W ℝ) : inner p 0 = 0 := by
  rw [inner_comm,inner_zero]

lemma inner_eq_zero_iff {p : MvPolynomial W ℝ} : inner p p = 0 ↔ p = 0 := by
  constructor
  · exact fun h => by_contra fun hp => (inner_pos hp).ne' h
  intro h
  rw [h,inner_zero]

lemma inner_monomial (e : W →₀ ℕ) (r : ℝ) (p : MvPolynomial W ℝ) :
    inner (monomial e r) p = (factorial e : ℝ) * r * p.coeff e := by
  rw [inner_sum_of_subset _ _ support_monomial_subset,sum_singleton,coeff_monomial,ite_eq_left rfl]

lemma inner_C (r : ℝ) (p : MvPolynomial W ℝ) : inner (C r) p = r * p.coeff 0 := by
  rw [← monomial_zero',inner_monomial,factorial_zero,Nat.cast_one,one_mul]

@[simp] lemma inner_C_C (r s : ℝ) : inner (C r : MvPolynomial W ℝ) (C s) = r*s := by
  rw [inner_C,coeff_C,ite_eq_left rfl]

end LogRank.ScaleFock
