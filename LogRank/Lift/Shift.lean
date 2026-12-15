module

public import LogRank.Lift.Projection
public import LogRank.Lift.Chang

/-!
# Walsh conjugation and iterated averaging

`shift a x A` is conjugation by the signs in the row at `x`. It suffices to
track quadratic forms on Walsh rows. This avoids a separate operator-norm
argument for the iteration of the averaging map.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Classical

namespace LogRank.Lift

variable {G ι α : Type} [AddCommGroup G] [Fintype ι] [Fintype α]

def row (a : ι → AddChar G ℂ) (x : G) (i : ι) := wal (a i) x

def walsh (a : ι → AddChar G ℂ) (X : Finset G) : Matrix X ι ℝ :=
  Matrix.of fun x ↦ row a x

def shift (a : ι → AddChar G ℂ) (x : G) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ row a x i * A i j * row a x j

def value (a : ι → AddChar G ℂ) (A : Matrix ι ι ℝ) (y : G) : ℝ :=
  row a y ⬝ᵥ (A *ᵥ row a y)

theorem shift_mulVec (a : ι → AddChar G ℂ) (x : G) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    shift a x A *ᵥ v = row a x * (A *ᵥ (row a x * v)) := by
  ext i
  simp [shift, mulVec, dotProduct, mul_sum, mul_assoc]

theorem shift_dot (a : ι → AddChar G ℂ) (x : G) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (shift a x A *ᵥ v) = (row a x * v) ⬝ᵥ (A *ᵥ (row a x * v)) := by
  rw [shift_mulVec]
  apply sum_congr rfl
  intro i _
  simp only [Pi.mul_apply]
  ring

theorem value_zero (a : ι → AddChar G ℂ) (A : Matrix ι ι ℝ) :
    value a A 0 = ∑ i, ∑ j, A i j := by
  simp [value, row, mulVec, dotProduct]

theorem value_sum (a : ι → AddChar G ℂ) (A : α → Matrix ι ι ℝ) (y : G) :
    value a (∑ i, A i) y = ∑ i, value a (A i) y := by
  simp only [value, sum_mulVec, dotProduct_sum]

theorem value_sub (a : ι → AddChar G ℂ) (A B : Matrix ι ι ℝ) (y : G) :
    value a (A-B) y = value a A y - value a B y := by
  simp only [value, sub_mulVec, dotProduct_sub]

theorem value_mavg (a : ι → AddChar G ℂ) (A : α → Matrix ι ι ℝ) (y : G) :
    value a (mavg A) y = avg (fun x ↦ value a (A x) y) := mavg_dot _ _ _

section Binary

variable (hG : ∀ x : G, x + x = 0)
include hG

theorem row_len (a : ι → AddChar G ℂ) (y : G) :
    row a y ⬝ᵥ row a y = Fintype.card ι := by
  simp [row, dotProduct, ← sq, wal_sq hG]

theorem row_len_mul (a : ι → AddChar G ℂ) (y : G) (v : ι → ℝ) :
    (row a y * v) ⬝ᵥ (row a y * v) = v ⬝ᵥ v := by
  apply sum_congr rfl
  intro i _
  simp only [row, Pi.mul_apply, ← sq, mul_pow, wal_sq hG, one_mul]

theorem value_shift (a : ι → AddChar G ℂ) (x : G) (A : Matrix ι ι ℝ) (y : G) :
    value a (shift a x A) y = value a A (x+y) := by
  have hr : row a (x+y) = row a x * row a y := funext (fun i ↦ wal_add hG (a i) x y)
  rw [value, shift_dot, value, hr]

theorem PositiveContraction.shifted (a : ι → AddChar G ℂ) (x : G)
    {A : Matrix ι ι ℝ} (hA : PositiveContraction A) : PositiveContraction (shift a x A) where
  symm := by
    ext i j
    have h : A j i = A i j := congrFun (congrFun hA.symm i) j
    simp only [shift, transpose_apply, of_apply, h]
    ring
  pos v := by rw [shift_dot]; exact hA.pos _
  op v := by
    rw [shift_mulVec, row_len_mul hG]
    have h := hA.op (row a x * v)
    rw [row_len_mul hG] at h
    exact h

theorem shift_trace (a : ι → AddChar G ℂ) (x : G) (A : Matrix ι ι ℝ) :
    (shift a x A).trace = A.trace := by
  apply sum_congr rfl
  intro i _
  simp only [shift, row, diag_apply, of_apply]
  rw [mul_comm _ (A i i), mul_assoc, ← sq, wal_sq hG, mul_one]

theorem value_abs_le (a : ι → AddChar G ℂ) {A : Matrix ι ι ℝ} (y : G)
    {t : ℝ} (ht : 0 ≤ t) (hA : OpLE A t) : |value a A y| ≤ t * Fintype.card ι := by
  simpa only [row_len hG, value] using hA.quadratic ht (row a y)

end Binary

/-- Conjugate repeatedly by independent uniform translates in `T`. -/
def smooth (a : ι → AddChar G ℂ) (T : Finset G) (A : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => A
  | m+1 => mavg (fun x : T ↦ shift a x (smooth a T A m))

section Smooth

variable (hG : ∀ x : G, x+x=0) (a : ι → AddChar G ℂ) (T : Finset G)
include hG

omit [Fintype ι] in
theorem smooth_entry (A : Matrix ι ι ℝ) (m : ℕ) (i j : ι) :
    smooth a T A m i j = A i j * bias T (a i + a j) ^ m := by
  induction m with
  | zero => simp [smooth]
  | succ m ih =>
    rw [smooth, mavg_apply]
    have he (x : T) : shift a x (smooth a T A m) i j =
        smooth a T A m i j * wal (a i + a j) x := by
      simp only [shift, row, of_apply, wal_add_char hG]
      ring
    simp only [he, avg_mul, ih, bias, pow_succ, mul_assoc]

variable [Nonempty T]

theorem smooth_trace (A : Matrix ι ι ℝ) (m : ℕ) : (smooth a T A m).trace = A.trace := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [smooth, mavg_trace, shift_trace hG, avg_const, ih]

theorem smooth_pos {A : Matrix ι ι ℝ} (hA : PositiveContraction A) (m : ℕ) :
    PositiveContraction (smooth a T A m) := by
  induction m with
  | zero => exact hA
  | succ m ih => exact .average (fun x : T ↦ ih.shifted hG a x)

theorem smooth_lower {A : Matrix ι ι ℝ} {d : ℝ}
    (h : ∀ x ∈ T, ∀ y, value a A y - d ≤ value a A (x+y)) (m : ℕ) (y : G) :
    value a A y - m * d ≤ value a (smooth a T A m) y := by
  induction m generalizing y with
  | zero => simp [smooth]
  | succ m ih =>
    rw [smooth, value_mavg, ← avg_const (α := T) (value a A y - ↑(m+1) * d)]
    apply avg_mono
    intro x
    rw [value_shift hG]
    push_cast
    linarith [h x x.property y, ih (x + y)]

end Smooth

/-- The analytic estimate after choosing the set of almost-periods.
It holds for any positive contraction with this row value at the origin. -/
theorem smooth_quotient (hG : ∀ x : G, x+x=0) (a : ι → AddChar G ℂ) (T : Finset G)
    [Nonempty T] {A : Matrix ι ι ℝ} (hA : PositiveContraction A)
    (h0 : value a A 0 = Fintype.card ι) {d : ℝ}
    (hT : ∀ x ∈ T, ∀ y, value a A y - d ≤ value a A (x+y))
    (H : AddSubgroup (AddChar G ℂ))
    (hH : ∀ b : AddChar G ℂ, 1 / 2 ≤ |bias T b| → b ∈ H) (m : ℕ) :
    ((univ.image (fun i ↦ QuotientAddGroup.mk' H (a i))).card : ℝ) ≤
      A.trace + m*d + (Fintype.card ι : ℝ)^2 * (1/2)^m := by
  let q := fun i ↦ QuotientAddGroup.mk' H (a i)
  have hoff (i j) (h : q i ≠ q j) : smooth a T A m i j ≤ (1/2)^m := by
    have hb : |bias T (a i + a j)| ≤ 1/2 := by
      apply le_of_not_ge
      intro hn
      apply h
      apply QuotientAddGroup.eq.mpr
      rw [char_neg hG]
      exact hH _ hn
    rw [smooth_entry hG]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_pow]
    exact (mul_le_mul (hA.op.entry zero_le_one i j)
      (pow_le_pow_left₀ (abs_nonneg _) hb m) (by positivity) zero_le_one).trans_eq (one_mul _)
  have hu := (smooth_pos hG a T hA m).partition q (by positivity) hoff
  have hl := smooth_lower hG a T hT m 0
  rw [smooth_trace hG] at hu
  rw [h0, value_zero] at hl
  change ((univ.image q).card : ℝ) ≤ _
  linarith

end LogRank.Lift
