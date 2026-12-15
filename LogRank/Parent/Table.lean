module

public import LogRank.Parent.Average

/-! Hiding one input in each column of a product table. The elementary
exchange identities let us work with arbitrary positions without introducing
conditional probability spaces. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Parent

variable {A I R : Type}

/-- Read the entries addressed by a position tuple. -/
def read (s : I → R) (T : R → I → A) : I → A := fun i => T (s i) i

variable [DecidableEq R]

/-- Hide each input in its column, at the specified position. -/
def hide (s : I → R) (x : I → A) (T : R → I → A) : R → I → A :=
  fun r i => if r = s i then x i else T r i

@[simp] lemma read_hide (s : I → R) (x : I → A) (T : R → I → A) :
    read s (hide s x T) = x := by
  funext i
  simp [read, hide]

@[simp] lemma hide_twice (s : I → R) (x : I → A) (T : R → I → A) :
    hide s (read s T) (hide s x T) = T := by
  funext r i
  by_cases h : r = s i <;> simp [read, hide, h]

variable [Fintype I] [Fintype R]

def tableLaw (ν : A → ℝ) : (R → I → A) → ℝ := iid (iid ν)

omit [DecidableEq R] in
lemma tableLaw_columns (ν : A → ℝ) (T : R → I → A) :
    tableLaw ν T = ∏ i, iid ν (fun r => T r i) := by
  unfold tableLaw iid
  exact prod_comm

lemma tableLaw_hide (ν : A → ℝ) (s : I → R) (x : I → A) (T : R → I → A) :
    iid ν (read s T) * tableLaw ν (hide s x T) = iid ν x * tableLaw ν T := by
  simp only [tableLaw_columns, iid, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => iid_repl ν (s i) (x i) (fun r => T r i)

def total [AddCommGroup A] (T : R → I → A) : A := ∑ r, ∑ i, T r i

lemma total_hide [AddCommGroup A] (s : I → R) (x : I → A) (T : R → I → A) :
    (∑ i, read s T i) + total (hide s x T) = (∑ i, x i) + total T := by
  unfold total
  rw [sum_comm (f := hide s x T), sum_comm (f := T), ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_repl (s i) (x i) (fun r => T r i)

lemma total_hide_eq [AddCommGroup A] (s : I → R) (x y : I → A) (T : R → I → A)
    (h : ∑ i, x i = ∑ i, y i) : total (hide s x T) = total (hide s y T) := by
  apply add_left_cancel (a := ∑ i, read s T i)
  rw [total_hide, total_hide, h]

/-- Permuting the rows separately within each column moves any position tuple to any other. -/
def move (s t : I → R) : (R → I → A) ≃ (R → I → A) :=
  Function.Involutive.toPerm (fun T r i => T (Equiv.swap (s i) (t i) r) i) (by
    intro T
    funext r i
    simp)

omit [Fintype I] [Fintype R] in
@[simp] lemma read_move (s t : I → R) (T : R → I → A) :
    read s (move s t T) = read t T := by
  funext i
  simp [read, move]

lemma tableLaw_move (ν : A → ℝ) (s t : I → R) (T : R → I → A) :
    tableLaw ν (move s t T) = tableLaw ν T := by
  rw [tableLaw_columns, tableLaw_columns]
  exact prod_congr rfl fun i _ => Equiv.prod_comp (Equiv.swap (s i) (t i)) (fun r => ν (T r i))

@[simp] lemma total_move [AddCommGroup A] (s t : I → R) (T : R → I → A) :
    total (move s t T) = total T := by
  unfold total
  rw [sum_comm, sum_comm (f := T)]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.swap (s i) (t i)) (fun r => T r i)

variable [Fintype A] [DecidableEq I] {ν : A → ℝ}

lemma law_table (hν : IsLaw ν) : IsLaw (tableLaw (R := R) (I := I) ν) :=
  law_iid (law_iid hν)

lemma avg_hide_exchange (ν : A → ℝ) (s : I → R) (F : (I → A) → (R → I → A) → ℝ) :
    avg (iid ν) (fun x => avg (tableLaw ν) (fun T => F (read s T) (hide s x T))) =
      avg (iid ν) (fun x => avg (tableLaw ν) (F x)) := by
  let e : (I → A) × (R → I → A) ≃ (I → A) × (R → I → A) :=
    Function.Involutive.toPerm (fun w => (read s w.2, hide s w.1 w.2)) (by
      rintro ⟨x, T⟩
      simp)
  rw [← avg_pair, ← avg_pair]
  exact avg_equiv e _ (fun w => F w.1 w.2) fun w => tableLaw_hide ν s w.1 w.2

lemma avg_hide (hν : IsLaw ν) (s : I → R) (F : (R → I → A) → ℝ) :
    avg (iid ν) (fun x => avg (tableLaw ν) (fun T => F (hide s x T))) =
      avg (tableLaw ν) F := by
  rw [avg_hide_exchange ν s (fun _ T => F T), avg_const (law_iid hν)]

/-- Biasing a tuple before hiding it is equivalent to weighting the reference
table at the hidden positions. -/
lemma avg_hide_bias (hν : IsLaw ν) (s : I → R)
    (d : (I → A) → ℝ) (F : (R → I → A) → ℝ) :
    avg (iid ν) (fun x => d x * avg (tableLaw ν) (fun T => F (hide s x T))) =
      avg (tableLaw ν) (fun T => d (read s T) * F T) := by
  rw [← avg_hide hν s (fun T => d (read s T) * F T)]
  simp only [read_hide, avg_smul]

lemma avg_read_move [AddCommGroup A] (ν : A → ℝ) (s t : I → R)
    (F : (I → A) → A → ℝ) :
    avg (tableLaw ν) (fun T => F (read s T) (total T)) =
      avg (tableLaw ν) (fun T => F (read t T) (total T)) := by
  rw [← avg_equiv (move s t) (tableLaw ν)
    (fun T => F (read s T) (total T)) (tableLaw_move ν s t)]
  simp only [read_move, total_move]

end LogRank.Parent
