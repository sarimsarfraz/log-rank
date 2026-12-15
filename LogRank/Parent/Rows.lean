module

public import LogRank.Parent.Law
public import LogRank.Parent.Table

/-! A second moment bound for hiding a tuple at a random row. The output
coordinate sits in a distinguished row. Conditional on this row, the
candidate row densities have vanishing pairwise covariance. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Parent

section Variance

variable {Ω R : Type} [Fintype Ω] [Fintype R] {p : Ω → ℝ} {B : ℝ}

/-- Orthogonality makes the second moment of a sum grow only linearly. -/
lemma variance_le (hp : IsLaw p) (f : R → Ω → ℝ)
    (hf : ∀ r x, f r x ^ 2 ≤ B ^ 2)
    (ho : ∀ r s, r ≠ s → avg p (fun x => f r x * f s x) = 0) :
    avg p (fun x => (∑ r, f r x) ^ 2) ≤ Fintype.card R * B ^ 2 := by
  calc
    _ = ∑ r, ∑ s, avg p (fun x => f r x * f s x) := by
      simp only [sq, sum_mul, mul_sum, avg_sum]
      exact sum_comm
    _ ≤ ∑ _r : R, B ^ 2 := by
      apply sum_le_sum
      intro r _
      rw [sum_eq_single r (fun s _ h => ho r s (Ne.symm h)) (by simp), ← avg_const hp (B ^ 2)]
      exact avg_mono hp fun x => by simpa only [sq] using hf r x
    _ = _ := by simp

/-- The centered sum has small correlation with *any* event, including a
data-dependent list failure. The inequality is the square of a real
difference, so it also covers probability-zero events. -/
lemma correlation_le (hp : IsLaw p) (S : Ω → ℝ) (P : Ω → Prop) {m : ℝ}
    (hm : 0 < m) (hB : 16 * B ^ 2 ≤ m)
    (hS : avg p (fun x => S x ^ 2) ≤ m * B ^ 2) :
    avg p (fun x => S x * mark (P x)) ≤ m / 4 := by
  apply le_of_mul_le_mul_left _ (show 0 < 8 * m by positivity)
  calc
    _ = avg p (fun x => 8 * m * (S x * mark (P x))) := (avg_smul _ _ _).symm
    _ ≤ avg p (fun x => 16 * S x ^ 2 + m ^ 2) := by
      apply avg_mono hp
      intro x
      nlinarith only [sq_nonneg (4 * S x - m * mark (P x)),
        mul_le_mul_of_nonneg_left (mark_sq_le (P x)) (sq_nonneg m)]
    _ = 16 * avg p (fun x => S x ^ 2) + m ^ 2 := by
      rw [avg_add, avg_smul, avg_const hp]
    _ ≤ _ := by nlinarith only [hS, mul_le_mul_of_nonneg_left hB hm.le]

end Variance

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
variable {ν : A → ℝ} {m : ℕ} {B : ℝ}

/-- A candidate placement uses the designated coordinate in row `none` and
all other coordinates in row `some r`. -/
def placement (i : I) (r : Fin m) : I → Option (Fin m) :=
  fun j => if j = i then none else some r

omit [Fintype A] [Fintype I] in
lemma read_placement (i : I) (r : Fin m) (T : Option (Fin m) → I → A) :
    read (placement i r) T = repl i (T none i) (T (some r)) := by
  funext j
  by_cases h : j = i <;> simp [h, read, placement]

/-- Subtract the row mean at the distinguished value. -/
def fluct (ν : A → ℝ) (d : (I → A) → ℝ) (i : I) (r : Fin m)
    (T : Option (Fin m) → I → A) : ℝ :=
  d (repl i (T none i) (T (some r))) - rowMean ν d i (T none i)

lemma fluct_sq_le (hν : IsLaw ν) (d : (I → A) → ℝ) (i : I)
    (hd : ∀ x, 0 ≤ d x ∧ d x ≤ B) (r : Fin m) (T : Option (Fin m) → I → A) :
    fluct ν d i r T ^ 2 ≤ B ^ 2 := by
  have h0 : 0 ≤ rowMean ν d i (T none i) :=
    avg_nonneg (law_iid hν) (fun x => (hd _).1)
  have h1 : rowMean ν d i (T none i) ≤ B :=
    (avg_mono (law_iid hν) (fun x => (hd (repl i (T none i) x)).2)).trans_eq
      (avg_const (law_iid hν) B)
  have h2 := hd (repl i (T none i) (T (some r)))
  unfold fluct
  apply sq_le_sq'
  · linarith
  · linarith

lemma fluct_orthogonal (hν : IsLaw ν) (d : (I → A) → ℝ) (i : I)
    (r s : Fin m) (hrs : r ≠ s) :
    avg (tableLaw ν) (fun T => fluct ν d i r T * fluct ν d i s T) = 0 := by
  have hrow := law_iid (I := I) hν
  have hsr : (some s : Option (Fin m)) ≠ some r := by simpa using Ne.symm hrs
  unfold tableLaw
  rw [← avg_repl hrow (some r), avg_comm]
  simp only [fluct, repl_away (show (none : Option (Fin m)) ≠ some r by simp),
    repl_away hsr, repl_at]
  rw [← avg_const (law_iid (I := Option (Fin m)) hrow) 0]
  apply avg_ext
  intro T
  rw [avg_mul, avg_sub, avg_const hrow]
  unfold rowMean
  rw [sub_self, zero_mul]

/-- Each candidate row gives the same biased miss probability `b`. Therefore
the centered sum tests that probability with a small error. -/
lemma random_row_le (hν : IsLaw ν) (d : (I → A) → ℝ) (i : I)
    (hd : ∀ x, 0 ≤ d x ∧ d x ≤ B) (hmean : ∀ a, rowMean ν d i a ≤ 2)
    (hm : 0 < (m : ℝ)) (hB : 16 * B ^ 2 ≤ (m : ℝ))
    (P : (Option (Fin m) → I → A) → Prop)
    (hP : avg (tableLaw ν) (fun T => mark (P T)) ≤ 1 / 16)
    (b : ℝ) (hb : ∀ r : Fin m,
      avg (tableLaw ν) (fun T => d (read (placement i r) T) * mark (P T)) = b) :
    b ≤ 1 / 2 := by
  let w := tableLaw (R := Option (Fin m)) (I := I) ν
  have hw : IsLaw w := law_table hν
  let a := avg w (fun T => rowMean ν d i (T none i) * mark (P T))
  have ha : a ≤ 1 / 8 := by
    calc
      _ ≤ avg w (fun T => 2 * mark (P T)) :=
        avg_mono hw fun T => mul_le_mul_of_nonneg_right (hmean _) (mark_nonneg _)
      _ = 2 * avg (tableLaw ν) (fun T => mark (P T)) := avg_smul _ _ _
      _ ≤ _ := by linarith
  let S := fun T => ∑ r : Fin m, fluct ν d i r T
  have hS : avg w (fun T => S T ^ 2) ≤ m * B ^ 2 := by
    simpa only [Fintype.card_fin] using
      variance_le hw (fluct ν d i) (fluct_sq_le hν d i hd) (fluct_orthogonal hν d i)
  have hid : avg w (fun T => S T * mark (P T)) = (m : ℝ) * (b - a) := by
    calc
      _ = ∑ r : Fin m, avg w (fun T => fluct ν d i r T * mark (P T)) := by
        simp only [S, sum_mul, avg_sum]
      _ = ∑ _r : Fin m, (b - a) := by
        apply sum_congr rfl
        intro r _
        unfold fluct
        simp only [sub_mul, avg_sub, ← read_placement, w, hb r]
        rfl
      _ = _ := by simp [mul_sub]
  have hc := correlation_le hw S P hm hB hS
  rw [hid] at hc
  have hba : b - a ≤ 1 / 4 := by
    apply le_of_mul_le_mul_left _ hm
    linarith
  linarith

end LogRank.Parent
