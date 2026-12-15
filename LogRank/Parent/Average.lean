module

public import LogRank.Probability
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Finite averages and a one-coordinate resampling identity for product laws. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Parent

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
variable {p q : A → ℝ} {f g : A → ℝ}

def avg (p f : A → ℝ) : ℝ := ∑ a, p a * f a

lemma avg_congr (h : ∀ a, p a ≠ 0 → f a = g a) : avg p f = avg p g := by
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ha]

lemma avg_ext (h : ∀ a, f a = g a) : avg p f = avg p g := by
  rw [funext h]

lemma avg_mono (hp : IsLaw p) (h : ∀ a, f a ≤ g a) : avg p f ≤ avg p g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hp.1 a)

lemma avg_nonneg (hp : IsLaw p) (h : ∀ a, 0 ≤ f a) : 0 ≤ avg p f :=
  sum_nonneg fun a _ => mul_nonneg (hp.1 a) (h a)

lemma avg_const (hp : IsLaw p) (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg, ← sum_mul, hp.2, one_mul]

lemma avg_add (p f g : A → ℝ) :
    avg p (fun a => f a + g a) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sub (p f g : A → ℝ) :
    avg p (fun a => f a - g a) = avg p f - avg p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_mul (p f : A → ℝ) (c : ℝ) : avg p (fun a => f a * c) = avg p f * c := by
  simp only [avg, sum_mul, mul_assoc]

lemma avg_smul (p : A → ℝ) (c : ℝ) (f : A → ℝ) :
    avg p (fun a => c * f a) = c * avg p f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma avg_sum (p : A → ℝ) (F : I → A → ℝ) :
    avg p (fun a => ∑ i, F i a) = ∑ i, avg p (F i) := by
  simp only [avg, mul_sum]
  exact sum_comm

lemma avg_comm (p : A → ℝ) (q : B → ℝ) (F : A → B → ℝ) :
    avg p (fun a => avg q (F a)) = avg q (fun b => avg p (fun a => F a b)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_le (hpq : ∀ a, p a ≤ q a) (hf : ∀ a, 0 ≤ f a) : avg p f ≤ avg q f :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hpq a) (hf a)

lemma avg_dom {C : ℝ} (hpq : ∀ a, p a ≤ C * q a) (hf : ∀ a, 0 ≤ f a) :
    avg p f ≤ C * avg q f := by
  rw [← avg_smul]
  apply sum_le_sum
  intro a _
  rw [mul_left_comm (q a) C, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hpq a) (hf a)

lemma avg_equiv (e : A ≃ B) (q : B → ℝ) (F : B → ℝ) (h : ∀ a, q (e a) = p a) :
    avg p (fun a => F (e a)) = avg q F := by
  unfold avg
  rw [← e.sum_comp (fun b => q b * F b)]
  exact sum_congr rfl fun a _ => by rw [h a]

lemma avg_pair (p : A → ℝ) (q : B → ℝ) (F : A → B → ℝ) :
    avg (fun z : A × B => p z.1 * q z.2) (fun z => F z.1 z.2) =
      avg p (fun a => avg q (F a)) := by
  simp only [avg, Fintype.sum_prod_type, mul_sum, mul_assoc]

omit [Fintype A] in
lemma iid_nonneg (hp : ∀ a, 0 ≤ p a) (x : I → A) : 0 ≤ iid p x :=
  prod_nonneg fun i _ => hp (x i)

variable [DecidableEq I]

lemma law_iid (hp : IsLaw p) : IsLaw (iid (I := I) p) := by
  refine ⟨iid_nonneg hp.1, ?_⟩
  unfold iid
  rw [← Fintype.prod_sum (fun (_ : I) (a : A) => p a)]
  simp only [hp.2, prod_const_one]

section Replace
omit [Fintype A] [Fintype I]

/-- Replace one coordinate of a tuple by a specified value. -/
def repl (i : I) (z : A) (x : I → A) : I → A := fun j => if j = i then z else x j

@[simp] lemma repl_at (i : I) (z : A) (x : I → A) : repl i z x i = z := by simp [repl]

@[simp] lemma repl_away {i j : I} (h : j ≠ i) (z : A) (x : I → A) :
    repl i z x j = x j := by simp [repl, h]

@[simp] lemma repl_twice (i : I) (z : A) (x : I → A) :
    repl i (x i) (repl i z x) = x := by
  ext j
  by_cases h : j = i <;> simp [h]

end Replace

omit [Fintype A] in
lemma iid_repl (p : A → ℝ) (i : I) (z : A) (x : I → A) :
    p (x i) * iid p (repl i z x) = p z * iid p x := by
  unfold iid
  rw [← mul_prod_erase _ (fun j => p (repl i z x j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => p (x j)) (mem_univ i), repl_at, mul_left_comm]
  congr 2
  exact prod_congr rfl fun j hj => by rw [repl_away (mem_erase.mp hj).1]

omit [Fintype A] in
lemma sum_repl [AddCommGroup A] (i : I) (z : A) (x : I → A) :
    x i + ∑ j, repl i z x j = z + ∑ j, x j := by
  rw [← add_sum_erase _ (fun j => repl i z x j) (mem_univ i),
    ← add_sum_erase _ x (mem_univ i), repl_at, add_left_comm]
  congr 2
  exact sum_congr rfl fun j hj => by rw [repl_away (mem_erase.mp hj).1]

/-- Exchanging a fresh independent sample with any fixed coordinate preserves
the product law. No support or positivity hypothesis is needed for this identity. -/
lemma avg_exchange (p : A → ℝ) (i : I) (F : A → (I → A) → ℝ) :
    avg p (fun z => avg (iid p) (fun x => F (x i) (repl i z x))) =
      avg p (fun z => avg (iid p) (F z)) := by
  let e : A × (I → A) ≃ A × (I → A) :=
    Function.Involutive.toPerm (fun w => (w.2 i, repl i w.1 w.2)) (by
      rintro ⟨z, x⟩
      simp)
  rw [← avg_pair, ← avg_pair]
  exact avg_equiv e _ (fun w => F w.1 w.2) fun w => iid_repl p i w.1 w.2

lemma avg_repl (hp : IsLaw p) (i : I) (F : (I → A) → ℝ) :
    avg p (fun z => avg (iid p) (fun x => F (repl i z x))) = avg (iid p) F := by
  rw [avg_exchange p i (fun _ x => F x), avg_const hp]

lemma avg_coord (hp : IsLaw p) (i : I) (F : A → ℝ) :
    avg (iid p) (fun x => F (x i)) = avg p F := by
  rw [← avg_repl hp i (fun x => F (x i))]
  simp only [repl_at, avg_const (law_iid hp)]

end LogRank.Parent
