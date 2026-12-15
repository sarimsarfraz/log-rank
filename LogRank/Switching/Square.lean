module
public import LogRank.Switching.Compile
public import LogRank.Switching.Rank

/-!
# Exact square preparation and the switching-cylinder equivalence
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

variable {f : X → Y → Bool} {m : ℕ}

/-- Multiplication of separated terms uses the conjunction of the two tests. -/
def mul (c : ℝ) (a b : Atom X Y) : Atom X Y :=
  ⟨fun x => a.test x && b.test x,fun y => c * a.coeff y * b.coeff y⟩

lemma mul_eval (c : ℝ) (a b : Atom X Y) (x : X) (y : Y) :
    (mul c a b).eval x y = c * a.eval x y * b.eval x y := by
  cases ha : a.test x <;> cases hb : b.test x <;> simp [mul,Atom.eval,bit,ha,hb]

lemma value_mul (c : ℝ) (g : Atom X Y) (G : List (Atom X Y)) (x : X) (y : Y) :
    value (G.map (mul c g)) x y = c * g.eval x y * value G x y := by
  simp only [value,List.map_map,Function.comp_def,mul_eval,List.sum_map_mul_left]

def ProductTest (f : X → Y → Bool) (q : X → Bool) :=
  ∃ j k, ∀ x, q x = (f x j && f x k)

lemma product_test (c : ℝ) {g a : Atom X Y} (hg : Original f g.test)
    (ha : Original f a.test) : ProductTest f (mul c g a).test := by
  obtain ⟨j,hj⟩ := hg
  obtain ⟨k,hk⟩ := ha
  exact ⟨j,k,fun x => by simp [mul,hj,hk]⟩

def square (f : X → Y → Bool) : Expansion f where
  F p := p^2
  zero := by norm_num
  count n := n+1
  ok := ProductTest f
  terms G g := (G.map (mul 2 g)) ++ [mul 1 g g]
  len G g := by simp
  good G g hG hg a hm := by
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      exact product_test 2 hg (hG b hb)
    rw [List.mem_singleton.mp hm]
    exact product_test 1 hg hg
  step G g x y := by
    rw [value_append,value_mul,value_single,mul_eval]
    ring

lemma length_square (n : ℕ) : lengthCost (fun m => m+1) n = n^2+n := by
  induction n with
  | zero => simp [lengthCost]
  | succ n ih =>
    have h : lag (fun m => m+1) n = n := by cases n <;> rfl
    rw [lengthCost,h,ih]
    ring

/-- Every p-update uses an original column, and every auxiliary update
uses a conjunction of two original columns. Constants are unnecessary. -/
theorem exact_path [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ L : List (Move X Y), L.length = (rank f)^2 + rank f ∧ writes L = rank f ∧
      (∀ a ∈ L, if a.axis = .p then Original f a.term.test else ProductTest f a.term.test) ∧
      Tracked (fun p => p^2) L ∧ ∀ x y, point L x y .p = bit (f x y) := by
  obtain ⟨L,hl,hw,ha,ht,he⟩ := (square f).compile
  exact ⟨L,hl.trans (length_square _),hw,ha,ht,he⟩

theorem restricted_path [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    Restricted f ((rank f)^2 + rank f) := by
  obtain ⟨L,hl,hw,ha,ht,he⟩ := exact_path f
  refine ⟨L,hl,?_,by rw [hw]; omega,ht,he⟩
  intro a h
  have hv := ha a h
  split at hv
  · exact .inr (.inl hv)
  exact .inr (.inr hv)

lemma Restricted.onCylinders (h : Restricted f m) : OnCylinders f m := by
  obtain ⟨L,rfl,_,_,ht,he⟩ := h
  refine ⟨path L,path_zero L,path_steps L,?_,?_⟩
  · intro i hi x y
    obtain ⟨b,hb⟩ := ht i hi
    unfold Cylinders path
    cases b
    · exact mul_eq_zero_of_left (sub_eq_zero.mpr (hb x y)) _
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (hb x y))
  simpa only [path,List.take_length] using he

lemma factors_writes (L : List (Move X Y)) :
    TwoThirds.Factors (fun x y => point L x y .p) (writes L) := by
  induction L using List.reverseRecOn with
  | nil => exact TwoThirds.Factors.zero
  | append_singleton L a ih =>
    simp only [point_append,point_single,Move.inc,writes_append]
    by_cases ha : a.axis = .p
    · have hw : writes [a] = 1 := by simp [writes,ha]
      simp only [ha,ite_true,hw]
      exact ih.add (TwoThirds.Factors.outer (fun x => bit (a.term.test x)) a.term.coeff)
    have hw : writes [a] = 0 := by simp [writes,ha]
    simpa [Ne.symm ha,hw] using ih

lemma Restricted.rank_le [Fintype Y] (h : Restricted f m) : (rank f)^2 ≤ m := by
  obtain ⟨L,_,_,hw,_,he⟩ := h
  have ht := (factors_writes L).rank_le
  simp only [he] at ht
  exact (Nat.pow_le_pow_left ht 2).trans hw

theorem restricted_iff : Conjecture ↔ Polylog Restricted := by
  constructor
  · exact fun h => polylog_of_rank h (fun _ _ hp => hp.onCylinders.rank_le)
  intro h
  apply conjecture_of_reduction h 2
  intro X Y _ _ f
  exact ⟨_,by nlinarith,restricted_path f⟩

theorem cylinders_iff : Conjecture ↔ Polylog OnCylinders := by
  constructor
  · exact fun h => polylog_of_rank h fun _ _ hp => hp.rank_le
  exact fun h => restricted_iff.mpr (polylog_of_imp h fun _ _ hp => hp.onCylinders)

end LogRank.Switching
