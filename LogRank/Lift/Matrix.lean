module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite real operator estimates

All bounds use unnormalized Euclidean squared length. For symmetric matrices,
a trace bound on a dyadic even power controls every quadratic form. This follows
from repeated Cauchy-Schwarz and needs no spectral calculus.
-/

@[expose] public section
noncomputable section

open Finset Matrix

namespace LogRank.Lift

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- Uniform scalar average over a finite type. -/
def avg (f : α → ℝ) : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

theorem avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ h x) (by positivity)

@[simp]
theorem avg_const [Nonempty α] (a : ℝ) : avg (fun _ : α ↦ a) = a := by
  have : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [avg, this]

theorem avg_add (f g : α → ℝ) : avg (fun x ↦ f x + g x) = avg f + avg g := by
  simp [avg, sum_add_distrib, mul_add]

theorem avg_mul (a : ℝ) (f : α → ℝ) : avg (fun x ↦ a * f x) = a * avg f := by
  simp [avg, ← mul_sum, mul_left_comm]

theorem avg_sum (f : α → ι → ℝ) :
    avg (fun x ↦ ∑ i, f x i) = ∑ i, avg (fun x ↦ f x i) := by
  simp only [avg, ← mul_sum]
  rw [sum_comm]

/-- Entrywise average, presented as a scalar multiple of a matrix sum. -/
def mavg (A : α → Matrix ι ι ℝ) : Matrix ι ι ℝ := (Fintype.card α : ℝ)⁻¹ • ∑ x, A x

omit [Fintype ι] in
theorem mavg_apply (A : α → Matrix ι ι ℝ) (i j : ι) :
    mavg A i j = avg (fun x ↦ A x i j) := by
  simp [mavg, avg, Matrix.sum_apply]

theorem mavg_dot (A : α → Matrix ι ι ℝ) (v w : ι → ℝ) :
    w ⬝ᵥ (mavg A *ᵥ v) = avg (fun x ↦ w ⬝ᵥ (A x *ᵥ v)) := by
  simp only [mavg, avg, smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum,
    smul_eq_mul]

omit [Fintype ι] in
theorem mavg_transpose {A : α → Matrix ι ι ℝ} (h : ∀ x, (A x)ᵀ = A x) :
    (mavg A)ᵀ = mavg A := by
  simp [mavg, transpose_sum, h]

theorem mavg_trace (A : α → Matrix ι ι ℝ) :
    (mavg A).trace = avg (fun x ↦ (A x).trace) := by
  simp [mavg, avg, trace_sum]

omit [Fintype ι] in
theorem centered_sum [Nonempty α] (A : α → Matrix ι ι ℝ) :
    ∑ x, (A x - mavg A) = 0 := by
  have : (Fintype.card α : ℝ) ≠ 0 := by positivity
  rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, mavg,
    smul_smul, mul_inv_cancel₀ this, one_smul, sub_self]

theorem len_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem cauchy (v w : ι → ℝ) : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ v w

theorem two_dot_le (v w : ι → ℝ) : 2 * (v ⬝ᵥ w) ≤ v ⬝ᵥ v + w ⬝ᵥ w := by
  have h := len_nonneg (v - w)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v] at h
  linarith

/-- An upper bound on the Euclidean operator norm, expressed without square roots. -/
def OpLE (M : Matrix ι ι ℝ) (t : ℝ) : Prop :=
  ∀ v, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ t ^ 2 * (v ⬝ᵥ v)

namespace OpLE

variable {M N : Matrix ι ι ℝ} {s t : ℝ}

theorem one [DecidableEq ι] : OpLE (1 : Matrix ι ι ℝ) 1 := by
  intro v
  simp

theorem mul (hM : OpLE M s) (hN : OpLE N t) : OpLE (M * N) (s * t) := by
  intro v
  rw [← mulVec_mulVec, mul_pow, mul_assoc]
  exact (hM _).trans (mul_le_mul_of_nonneg_left (hN v) (sq_nonneg _))

theorem sub (hM : OpLE M 1) (hN : OpLE N 1) : OpLE (M - N) 2 := by
  intro v
  have h := len_nonneg ((M *ᵥ v) + (N *ᵥ v))
  rw [add_dotProduct, dotProduct_add, dotProduct_add] at h
  rw [sub_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  linarith [hM v, hN v]

theorem average [Nonempty α] {A : α → Matrix ι ι ℝ}
    (hA : ∀ x, OpLE (A x) 1) : OpLE (mavg A) 1 := by
  intro v
  let w := mavg A *ᵥ v
  have h : avg (fun x ↦ 2 * (w ⬝ᵥ (A x *ᵥ v))) ≤ avg (fun _ : α ↦ w ⬝ᵥ w + v ⬝ᵥ v) := by
    apply avg_mono
    intro x
    have ha := hA x v
    simp only [one_pow, one_mul] at ha
    exact (two_dot_le _ _).trans (add_le_add le_rfl ha)
  rw [avg_mul, ← mavg_dot, avg_const] at h
  change 2 * (w ⬝ᵥ w) ≤ _ at h
  change w ⬝ᵥ w ≤ _
  linarith

theorem quadratic (hM : OpLE M t) (ht : 0 ≤ t) (v : ι → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ t * (v ⬝ᵥ v) := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg ht (len_nonneg _))
  exact (cauchy _ _).trans <| (mul_le_mul_of_nonneg_left (hM v) (len_nonneg _)).trans_eq
    (by ring)

theorem entry (hM : OpLE M t) (ht : 0 ≤ t) (i j : ι) : |M i j| ≤ t := by
  classical
  have h := hM (Pi.single j 1)
  rw [mulVec_single_one, single_dotProduct, Pi.single_eq_same, one_mul, mul_one] at h
  apply abs_le_of_sq_le_sq _ ht
  rw [sq]
  exact (single_le_sum (f := fun k ↦ M k j * M k j)
    (fun k _ ↦ mul_self_nonneg _) (mem_univ i)).trans h

theorem trace_le (hM : OpLE M t) (ht : 0 ≤ t) :
    M.trace ≤ Fintype.card ι * t := by
  calc
    M.trace ≤ ∑ _i : ι, t := sum_le_sum fun i _ ↦ (le_abs_self _).trans (hM.entry ht i i)
    _ = _ := by simp

end OpLE

variable [DecidableEq ι]

theorem trace_even_nonneg {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (p : ℕ) :
    0 ≤ (M ^ (2 * p)).trace := by
  rw [mul_comm, pow_mul, sq]
  have hs : (M ^ p)ᵀ = M ^ p := by rw [transpose_pow, hM]
  apply sum_nonneg
  intro i _
  simp only [diag_apply, Matrix.mul_apply]
  apply sum_nonneg
  intro j _
  rw [show (M ^ p) j i = (M ^ p) i j from congrFun (congrFun hs i) j]
  exact mul_self_nonneg _

theorem opLE_of_trace_sq {M : Matrix ι ι ℝ} {t : ℝ}
    (hM : Mᵀ = M) (h : (M ^ 2).trace ≤ t ^ 2) : OpLE M t := by
  have hm : (∑ i, M i ⬝ᵥ M i) ≤ t ^ 2 := by
    rw [sq, trace] at h
    refine le_trans (le_of_eq ?_) h
    apply sum_congr rfl
    intro i _
    rw [diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun j _ ↦ congrArg (M i j * ·) (congrFun (congrFun hM i) j).symm
  intro v
  calc
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ ∑ i, (M i ⬝ᵥ M i) * (v ⬝ᵥ v) := by
      apply sum_le_sum
      intro i _
      exact (sq (M i ⬝ᵥ v)).symm.trans_le (cauchy _ _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hm (len_nonneg _)

theorem opLE_of_sq {M : Matrix ι ι ℝ} {t : ℝ}
    (hM : Mᵀ = M) (h : OpLE (M ^ 2) (t ^ 2)) : OpLE M t := by
  intro v
  have hq := (le_abs_self _).trans (h.quadratic (sq_nonneg _) v)
  rw [sq (M : Matrix ι ι ℝ), ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    hM] at hq
  exact hq

/-- The dyadic trace test for the operator norm of a symmetric matrix. -/
theorem opLE_of_trace {M : Matrix ι ι ℝ} {t : ℝ} (hM : Mᵀ = M) (j : ℕ)
    (h : (M ^ (2 * 2 ^ j)).trace ≤ t ^ (2 * 2 ^ j)) : OpLE M t := by
  induction j generalizing M t with
  | zero =>
    simp only [pow_zero, mul_one] at h
    exact opLE_of_trace_sq hM h
  | succ j ih =>
    refine opLE_of_sq hM (ih (by rw [transpose_pow, hM]) ?_)
    rw [← pow_mul, ← pow_mul, show 2 * (2 * 2 ^ j) = 2 * 2 ^ (j + 1) by rw [pow_succ']]
    exact h

end LogRank.Lift
