module

public import LogRank.Probability
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite probability laws

Basic identities for expectations and the law of an independent sum.
The entropy argument only needs finite sums of real weights.
-/

@[expose] public section
noncomputable section

namespace LogRank.Entropy

open Finset
open scoped Classical

/-- A probability mass function on a finite set. -/
structure Law (A : Type) [Fintype A] where
  mass : A → ℝ
  nn : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable {A : Type} [Fintype A]

instance : CoeFun (Law A) (fun _ => A → ℝ) := ⟨Law.mass⟩

@[ext]
theorem ext {p q : Law A} (h : ∀ x, p x = q x) : p = q := by
  cases p
  cases q
  congr
  exact funext h

theorem isLaw (p : Law A) : IsLaw p := ⟨p.nn,p.total⟩

theorem le_one (p : Law A) (x : A) : p x ≤ 1 :=
  (single_le_sum (f := p) (fun y _ => p.nn y) (mem_univ x)).trans_eq p.total

theorem exists_pos (p : Law A) : ∃ x, 0 < p x := by
  by_contra! h
  have := sum_nonpos (s := univ) (fun x _ => h x)
  rw [p.total] at this
  norm_num at this

/-- Expectation against a finite distribution. -/
def E (p : Law A) (f : A → ℝ) : ℝ := ∑ x, p x * f x

variable (p : Law A)

theorem E_congr {f g : A → ℝ} (h : ∀ x, 0 < p x → f x = g x) :
    p.E f = p.E g := by
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  rw [h x hx]

theorem E_mono {f g : A → ℝ} (h : ∀ x, 0 < p x → f x ≤ g x) :
    p.E f ≤ p.E g := by
  refine sum_le_sum fun x _ => ?_
  rcases (p.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le

theorem E_nonneg {f : A → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.E f :=
  sum_nonneg fun x _ => mul_nonneg (p.nn x) (h x)

theorem E_le_of_forall_le {f : A → ℝ} {b : ℝ} (h : ∀ x, 0 < p x → f x ≤ b) :
    p.E f ≤ b := by
  refine (p.E_mono (g := fun _ => b) h).trans_eq ?_
  simp [E,← sum_mul,p.total]

theorem le_E_of_forall_le {f : A → ℝ} {b : ℝ} (h : ∀ x, 0 < p x → b ≤ f x) :
    b ≤ p.E f := by
  refine le_trans ?_ (p.E_mono (f := fun _ => b) h)
  simp [E,← sum_mul,p.total]

@[simp] theorem E_const (c : ℝ) : p.E (fun _ => c) = c := by
  simp [E,← sum_mul,p.total]

theorem E_add (f g : A → ℝ) :
    p.E (fun x => f x + g x) = p.E f + p.E g := by
  simp [E,mul_add,sum_add_distrib]

theorem E_sub (f g : A → ℝ) :
    p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp [E,mul_sub,sum_sub_distrib]

theorem E_mul_left (c : ℝ) (f : A → ℝ) :
    p.E (fun x => c * f x) = c * p.E f := by
  simp only [E,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem E_comm {B : Type} [Fintype B] (q : Law B) (f : A → B → ℝ) :
    p.E (fun x => q.E (f x)) = q.E (fun y => p.E (fun x => f x y)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Point mass. -/
def atom (a : A) : Law A where
  mass x := if x = a then 1 else 0
  nn x := by split <;> simp
  total := by simp

@[simp] theorem atom_E (a : A) (f : A → ℝ) : (atom a).E f = f a := by
  simp [E,atom]

theorem ext_E {p q : Law A} (h : ∀ f, p.E f = q.E f) : p = q := by
  ext x
  simpa [E] using h (fun y => if y = x then 1 else 0)

variable [AddCommGroup A]

theorem sum_shift (x : A) (f : A → ℝ) : ∑ y, f (x+y) = ∑ y, f y :=
  Equiv.sum_comp (Equiv.addLeft x) f

theorem sum_unshift (x : A) (f : A → ℝ) : ∑ y, f (y-x) = ∑ y, f y := by
  simp only [sub_eq_add_neg]
  exact Equiv.sum_comp (Equiv.addRight (-x)) f

/-- Law of the sum of two independent samples. -/
def conv (q : Law A) : Law A where
  mass z := p.E (fun x => q (z-x))
  nn z := p.E_nonneg fun x => q.nn _
  total := by
    simp only [E]
    rw [sum_comm]
    simp only [← mul_sum,sum_unshift,q.total,mul_one,p.total]

scoped infixl:70 " ⊛ " => LogRank.Entropy.Law.conv

variable (q u : Law A)

theorem conv_apply (z : A) : (p ⊛ q) z = p.E (fun x => q (z-x)) := rfl

theorem E_conv (f : A → ℝ) :
    (p ⊛ q).E f = p.E fun x => q.E fun y => f (x+y) := by
  simp only [E,conv_apply,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_shift x (fun z => p x * q (z - x) * f z)]
  simp [mul_assoc]

theorem conv_comm : p ⊛ q = q ⊛ p := by
  apply ext_E
  intro f
  rw [E_conv,E_conv,E_comm]
  simp [add_comm]

theorem conv_assoc : p ⊛ q ⊛ u = p ⊛ (q ⊛ u) := by
  apply ext_E
  intro f
  simp only [E_conv,add_assoc]

@[simp] theorem conv_atom_zero : p ⊛ atom 0 = p := by
  apply ext_E
  simp [E_conv]

@[simp] theorem atom_zero_conv : atom 0 ⊛ p = p := by
  rw [conv_comm,conv_atom_zero]

theorem mul_le_conv (x y : A) : p x * q y ≤ (p ⊛ q) (x+y) := by
  rw [conv_apply,E]
  simpa using (single_le_sum (f := fun t => p t * q (x+y-t))
    (fun t _ => mul_nonneg (p.nn t) (q.nn _)) (mem_univ x))

theorem conv_pos {x y : A} (hx : 0 < p x) (hy : 0 < q y) : 0 < (p ⊛ q) (x+y) :=
  (mul_pos hx hy).trans_le (p.mul_le_conv q x y)

/-- Law of the sum of independent samples. -/
def walk : ℕ → Law A
  | 0 => atom 0
  | n+1 => p ⊛ walk n

@[simp] theorem walk_zero : p.walk 0 = atom 0 := rfl

theorem walk_succ (n : ℕ) : p.walk (n+1) = p ⊛ p.walk n := rfl

@[simp] theorem walk_one : p.walk 1 = p := by
  rw [walk_succ,walk_zero,conv_atom_zero]

theorem walk_add (n m : ℕ) : p.walk (n+m) = p.walk n ⊛ p.walk m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,walk_succ,walk_succ,ih,conv_assoc]

end Law
end LogRank.Entropy
