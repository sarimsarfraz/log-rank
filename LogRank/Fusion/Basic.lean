module

public import LogRank.Certificate
public import LogRank.Parent.Law

/-! We use nonnegative test functions to express domination of output laws.
The two formulations agree even when some reference weights vanish.
A batch remembers the two output tuples separately until the last reindexing. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Fusion

open Parent

lemma mark_and (P Q : Prop) : mark (P ∧ Q) = mark P * mark Q := by
  by_cases h : P <;> simp [h]

lemma mark_le_one (P : Prop) : mark P ≤ 1 := by
  by_cases h : P <;> simp [h]

lemma mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases hp : P
  · rw [mark_true hp, mark_true (h hp)]
  · rw [mark_false hp]
    exact mark_nonneg _

lemma mark_le_mul {P : Prop} {x y : ℝ} (hy : 0 ≤ y) (h : P → x ≤ y) : mark P * x ≤ y := by
  by_cases hp : P
  · rw [mark_true hp, one_mul]
    exact h hp
  · rw [mark_false hp, zero_mul]
    exact hy

variable {A I U X Y : Type} [Fintype A]
  [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p : A → ℝ} {C : ℝ}

lemma mass_avg (p : A → ℝ) (E : (I → A) → Prop) :
    mass p E = avg (iid p) (fun x => mark (E x)) := by
  simp [mass, avg, mark, mul_ite]

lemma avg_mark (p : A → ℝ) (E : A → Prop) :
    (∑ x, if E x then p x else 0) = avg p (fun x => mark (E x)) := by
  simp [avg, mark, mul_ite]

lemma avg_mark_eq (p : A → ℝ) (a : A) : avg p (fun x => mark (x = a)) = p a := by
  simp [avg, mark]

lemma avg_mark_le_one (hp : IsLaw p) (E : A → Prop) :
    avg p (fun x => mark (E x)) ≤ 1 :=
  (avg_mono hp (fun x => mark_le_one (E x))).trans_eq (avg_const hp 1)

lemma avg₂_mono {B : Type} [Fintype B] {q : B → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    {f g : A → B → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    avg p (fun x => avg q (f x)) ≤ avg p (fun x => avg q (g x)) :=
  avg_mono hp fun x => avg_mono hq (h x)

/-- The cap on a single output tuple in its test-function form. -/
def Cap (p : A → ℝ) (ok : (I → A) → (U → A) → Prop)
    (out : (I → A) → (U → A) → (X → A)) (C : ℝ) : Prop :=
  ∀ F : (X → A) → ℝ, (∀ y, 0 ≤ F y) →
    avg (iid p) (fun x => avg (iid p) (fun u => mark (ok x u) * F (out x u))) ≤
      C * avg (iid p) F

lemma cap_iff (p : A → ℝ) (ok : (I → A) → (U → A) → Prop)
    (out : (I → A) → (U → A) → (X → A)) (C : ℝ) :
    Cap p ok out C ↔ ∀ y,
      (∑ x, ∑ u, if ok x u ∧ out x u = y then iid p x * iid p u else 0) ≤ C * iid p y := by
  have hat (y : X → A) :
      (∑ x, ∑ u, if ok x u ∧ out x u = y then iid p x * iid p u else 0) =
        avg (iid p) (fun x => avg (iid p)
          (fun u => mark (ok x u) * mark (out x u = y))) := by
    simp only [← mark_and]
    simp only [avg, mark, mul_sum, mul_ite, mul_zero, mul_one]
  simp_rw [hat]
  constructor
  · intro h y
    simpa only [avg_mark_eq] using h (fun z => mark (z = y)) (fun _ => mark_nonneg _)
  · intro h F hF
    have hsum (z : X → A) : (∑ y, mark (z = y) * F y) = F z := by simp [mark]
    calc
      _ = ∑ y, avg (iid p) (fun x => avg (iid p)
            (fun u => mark (ok x u) * mark (out x u = y))) * F y := by
        simp only [← avg_mul, ← avg_sum, mul_assoc, ← mul_sum, hsum]
      _ ≤ ∑ y, C * iid p y * F y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h y) (hF y)
      _ = _ := by simp only [avg, mul_sum, mul_assoc]

/-- Two separately indexed output tuples with one designated entry each.
The visible tuple is indexed by `I` and the auxiliary tuple by `U`. -/
structure Batch (A I U X Y : Type) where
  i : X
  j : Y
  ok : (I → A) → (U → A) → Prop
  first : (I → A) → (U → A) → (X → A)
  second : (I → A) → (U → A) → (Y → A)

namespace Batch

variable (B : Batch A I U X Y)

def Sound [AddCommGroup A] (E : (I → A) → Prop) (g h : (I → A) → A) : Prop :=
  ∀ z u, B.ok z u → E z ∧ B.first z u B.i = g z ∧ B.second z u B.j = h z ∧
    (∑ a, B.first z u a) + (∑ b, B.second z u b) = (∑ a, z a) + ∑ b, u b

def Bounded (p : A → ℝ) (C : ℝ) : Prop :=
  ∀ F : (X → A) → (Y → A) → ℝ, (∀ x y, 0 ≤ F x y) →
    avg (iid p) (fun z => avg (iid p) (fun u =>
      mark (B.ok z u) * F (B.first z u) (B.second z u))) ≤
      C * avg (iid p) (fun x => avg (iid p) (F x))

def share (p : A → ℝ) (z : I → A) : ℝ :=
  avg (iid p) (fun u => mark (B.ok z u))

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
lemma share_range (hp : IsLaw p) (z : I → A) : 0 ≤ B.share p z ∧ B.share p z ≤ 1 :=
  ⟨avg_nonneg (law_iid hp) (fun _ => mark_nonneg _), avg_mark_le_one (law_iid hp) _⟩

end Batch
end LogRank.Fusion
