module

public import LogRank.Fusion.Kernel
public import LogRank.GroupFusion.Spec

/-! Apply the substochastic swap kernel to two designated coordinates.
Resampling those coordinates independently proves the density bound on the
full tuples. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

open Parent Fusion

variable {A X Y M : Type} [Fintype A] [AddCommMonoid M]
  {p : A → ℝ} {key : A → M} {Q : A → A → A → A → ℝ} {t : ℝ}

lemma avg_keySwap (hq : KeySwap key p Q) (G : A → A → ℝ) (hG : ∀ a b, 0 ≤ G a b) :
    avg p (fun a => avg p (fun b => ∑ u, ∑ v, Q a b u v * G u v)) ≤
      avg p (fun u => avg p (G u)) := by
  have hc (u v : A) : avg p (fun a => avg p (fun b => Q a b u v)) ≤ p u * p v := by
    simpa only [avg, mul_sum, mul_assoc] using hq.output u v
  calc
    _ = ∑ u, ∑ v, avg p (fun a => avg p (fun b => Q a b u v)) * G u v := by
      simp only [avg_sum, avg_mul]
    _ ≤ ∑ u, ∑ v, p u * p v * G u v :=
      sum_le_sum fun u _ => sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (hc u v) (hG u v)
    _ = _ := by simp only [avg, mul_sum, mul_assoc]

variable [DecidableEq X] [DecidableEq Y]

lemma key_kernel_nonneg (hq : KeySwap key p Q) (i : X) (j : Y)
    (F : (X → A) → (Y → A) → ℝ) (hF : ∀ x y, 0 ≤ F x y) (x y) :
    0 ≤ kernel Q i j F x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (hq.nonneg _ _ _ _) (hF _ _)

lemma key_kernel_atom (hq : KeySwap key p Q) (i : X) (j : Y)
    (F : (X → A) → (Y → A) → ℝ) (hF : ∀ x y, 0 ≤ F x y)
    (x : X → A) (y : Y → A) (a b : A) (ht : t ≤ Q (x i) (y j) a b) :
    t * F (repl i a x) (repl j b y) ≤ kernel Q i j F x y := by
  let H := fun u v => Q (x i) (y j) u v * F (repl i u x) (repl j v y)
  have hH (u v) : 0 ≤ H u v := mul_nonneg (hq.nonneg _ _ _ _) (hF _ _)
  calc
    _ ≤ H a b := mul_le_mul_of_nonneg_right ht (hF _ _)
    _ ≤ ∑ v, H a v := single_le_sum (fun v _ => hH a v) (mem_univ b)
    _ ≤ ∑ u, ∑ v, H u v :=
      single_le_sum (fun u _ => sum_nonneg (fun v _ => hH u v)) (mem_univ a)

variable [Fintype X] [Fintype Y]

lemma key_kernel_bound (hp : IsLaw p) (hq : KeySwap key p Q) (i : X) (j : Y)
    (F : (X → A) → (Y → A) → ℝ) (hF : ∀ x y, 0 ≤ F x y) :
    avg (iid p) (fun x => avg (iid p) (kernel Q i j F x)) ≤
      avg (iid p) (fun x => avg (iid p) (F x)) := by
  let G := fun a b => avg (iid p) (fun x => avg (iid p)
    (fun y => F (repl i a x) (repl j b y)))
  have hG (a b) : 0 ≤ G a b :=
    avg_nonneg (law_iid hp) fun _ => avg_nonneg (law_iid hp) fun _ => hF _ _
  rw [← avg_two_repl hp i j (kernel Q i j F), ← avg_two_repl hp i j F]
  refine le_trans (le_of_eq ?_) (avg_keySwap hq G hG)
  simp only [kernel, repl_at, overwrite, avg_sum, avg_smul, G]

omit [Fintype A] in
lemma key_repl (key : A → M) (i : X) (a : A) (x : X → A) :
    (∑ r, key (repl i a x r)) = key a + ∑ r ∈ univ.erase i, key (x r) := by
  rw [← add_sum_erase _ _ (mem_univ i), repl_at]
  congr 1
  exact sum_congr rfl fun r hr => by simp [repl, (mem_erase.mp hr).1]

omit [Fintype A] in
/-- Replacing the two designated entries preserves the whole key, even
when the monoid of keys does not admit cancellation. -/
lemma key_replace_totals (key : A → M) (i : X) (j : Y) (x : X → A) (y : Y → A) {a b : A}
    (h : key (x i) + key (y j) = key a + key b) :
    (∑ r, key (repl i a x r)) + (∑ s, key (repl j b y s)) =
      (∑ r, key (x r)) + ∑ s, key (y s) := by
  rw [key_repl, key_repl, add_add_add_comm, ← h, add_add_add_comm,
    add_sum_erase _ (fun r => key (x r)) (mem_univ i),
    add_sum_erase _ (fun s => key (y s)) (mem_univ j)]

end LogRank.GroupFusion
