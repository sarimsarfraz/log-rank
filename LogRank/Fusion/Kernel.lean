module

public import LogRank.Fusion.Basic

/-! Apply the substochastic swap kernel to two designated coordinates.
Resampling those coordinates independently proves the density bound on the
full tuples. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Fusion

open Parent

variable {A X Y : Type} [Fintype A] [AddCommGroup A]
  {p : A → ℝ} {σ : A → ℂ} {W : A → A → A → A → ℝ} {ε t : ℝ}

def loss (W : A → A → A → A → ℝ) (a b : A) : ℝ :=
  1 - ∑ u, ∑ v, W a b u v

lemma loss_nonneg (hw : Swap p σ W ε) (a b : A) : 0 ≤ loss W a b :=
  sub_nonneg.mpr (hw.2.2.1 a b)

lemma avg_swap (hw : Swap p σ W ε) (G : A → A → ℝ) (hG : ∀ a b, 0 ≤ G a b) :
    avg p (fun a => avg p (fun b => ∑ u, ∑ v, W a b u v * G u v)) ≤
      6 * avg p (fun u => avg p (G u)) := by
  have hc (u v : A) : avg p (fun a => avg p (fun b => W a b u v)) ≤ 6 * p u * p v := by
    simpa only [avg, mul_sum, mul_assoc] using hw.2.2.2.2.1 u v
  calc
    _ = ∑ u, ∑ v, avg p (fun a => avg p (fun b => W a b u v)) * G u v := by
      simp only [avg_sum, avg_mul]
    _ ≤ ∑ u, ∑ v, 6 * p u * p v * G u v :=
      sum_le_sum fun u _ => sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (hc u v) (hG u v)
    _ = _ := by simp only [avg, mul_sum, mul_assoc]

variable [DecidableEq X] [DecidableEq Y]

/-- Test a pair of output tuples after swapping the indicated entries. -/
def kernel (W : A → A → A → A → ℝ) (i : X) (j : Y)
    (F : (X → A) → (Y → A) → ℝ) (x : X → A) (y : Y → A) : ℝ :=
  ∑ a, ∑ b, W (x i) (y j) a b * F (repl i a x) (repl j b y)

lemma kernel_nonneg (hw : Swap p σ W ε) (i : X) (j : Y)
    (F : (X → A) → (Y → A) → ℝ) (hF : ∀ x y, 0 ≤ F x y) (x y) :
    0 ≤ kernel W i j F x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (hw.2.1 _ _ _ _) (hF _ _)

lemma kernel_atom (hw : Swap p σ W ε) (i : X) (j : Y)
    (F : (X → A) → (Y → A) → ℝ) (hF : ∀ x y, 0 ≤ F x y)
    (x : X → A) (y : Y → A) (a b : A) (ht : t ≤ W (x i) (y j) a b) :
    t * F (repl i a x) (repl j b y) ≤ kernel W i j F x y := by
  let H := fun u v => W (x i) (y j) u v * F (repl i u x) (repl j v y)
  have hH (u v) : 0 ≤ H u v := mul_nonneg (hw.2.1 _ _ _ _) (hF _ _)
  calc
    _ ≤ H a b := mul_le_mul_of_nonneg_right ht (hF _ _)
    _ ≤ ∑ v, H a v := single_le_sum (fun v _ => hH a v) (mem_univ b)
    _ ≤ ∑ u, ∑ v, H u v :=
      single_le_sum (fun u _ => sum_nonneg (fun v _ => hH u v)) (mem_univ a)

omit [Fintype A] [AddCommGroup A] in
lemma overwrite (i : X) (a b : A) (x : X → A) :
    repl i a (repl i b x) = repl i a x := by
  funext j
  by_cases h : j = i <;> simp [h]

variable [Fintype X] [Fintype Y]

omit [AddCommGroup A] in
lemma avg_two_repl (hp : IsLaw p) (i : X) (j : Y)
    (F : (X → A) → (Y → A) → ℝ) :
    avg p (fun a => avg p (fun b => avg (iid p) (fun x => avg (iid p)
      (fun y => F (repl i a x) (repl j b y))))) =
      avg (iid p) (fun x => avg (iid p) (F x)) := by
  rw [← avg_repl hp i (fun x => avg (iid p) (F x))]
  apply avg_ext
  intro a
  rw [avg_comm]
  apply avg_ext
  intro x
  exact avg_repl hp j (F (repl i a x))

lemma kernel_bound (hp : IsLaw p) (hw : Swap p σ W ε) (i : X) (j : Y)
    (F : (X → A) → (Y → A) → ℝ) (hF : ∀ x y, 0 ≤ F x y) :
    avg (iid p) (fun x => avg (iid p) (kernel W i j F x)) ≤
      6 * avg (iid p) (fun x => avg (iid p) (F x)) := by
  let G := fun a b => avg (iid p) (fun x => avg (iid p)
    (fun y => F (repl i a x) (repl j b y)))
  have hG (a b) : 0 ≤ G a b :=
    avg_nonneg (law_iid hp) fun _ => avg_nonneg (law_iid hp) fun _ => hF _ _
  rw [← avg_two_repl hp i j (kernel W i j F), ← avg_two_repl hp i j F]
  refine le_trans (le_of_eq ?_) (avg_swap hw G hG)
  simp only [kernel, repl_at, overwrite, avg_sum, avg_smul, G]

lemma loss_bound (hp : IsLaw p) (hw : Swap p σ W ε) (i : X) (j : Y) :
    avg (iid p) (fun x => avg (iid p) (fun y => loss W (x i) (y j))) ≤ 4 * ε := by
  simp only [avg_coord hp j (loss W _), avg_coord hp i (fun a => avg p (loss W a))]
  simpa only [avg, loss, mul_sum, mul_assoc] using hw.2.2.2.1

omit [Fintype A] in
/-- The sum of the two complete tuples is unchanged whenever the
replacement pair has positive kernel mass. -/
lemma replace_totals (i : X) (j : Y) (x : X → A) (y : Y → A) {a b : A}
    (h : x i + y j = a + b) :
    (∑ r, repl i a x r) + (∑ s, repl j b y s) = (∑ r, x r) + ∑ s, y s := by
  apply add_left_cancel (a := x i + y j)
  rw [add_add_add_comm, sum_repl, sum_repl, add_add_add_comm, h]

end LogRank.Fusion
