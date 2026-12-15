module
public import LogRank.Ordered.Basic
public import LogRank.TwoThirds.Interpolation

/-! Rank bounds for private outputs, finite sums, products and displacements. -/
@[expose] public section
noncomputable section
namespace LogRank
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {s : ℕ → X → Y → ℝ}

namespace TwoThirds.Factors
variable {f : X → Y → ℝ}

lemma relax (h : Factors f n) (hle : n ≤ m) : Factors f m := by
  obtain ⟨I,fi,hi,w⟩ := h
  exact ⟨I,fi,hi.trans hle,w⟩

lemma restrict (h : Factors f n) (u : Z → X) (v : W → Y) :
    Factors (fun z w => f (u z) (v w)) n := by
  obtain ⟨I,fi,hi,A,B,he⟩ := h
  exact ⟨I,fi,hi,fun i => A i ∘ u,fun i => B i ∘ v,fun _ _ => he _ _⟩

lemma zero : Factors (fun (_ : X) (_ : Y) => (0:ℝ)) 0 :=
  ⟨Empty,inferInstance,by simp,0,0,fun _ _ => by simp⟩

lemma outer (a : X → ℝ) (b : Y → ℝ) : Factors (fun x y => a x * b y) 1 :=
  ⟨Unit,inferInstance,by simp,fun _ => a,fun _ => b,fun _ _ => by simp⟩

lemma total (I : Finset Z) (F : Z → X → Y → ℝ) (h : ∀ i ∈ I, Factors (F i) n) :
    Factors (fun x y => ∑ i ∈ I, F i x y) (I.card*n) := by
  induction I using Finset.induction_on with
  | empty => simpa using (zero (X := X) (Y := Y))
  | @insert i I hi ih =>
    simp_rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm (I.card*n)]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma product (I : Finset Z) (F : Z → X → Y → ℝ) (h : ∀ i ∈ I, Factors (F i) n) :
    Factors (fun x y => ∏ i ∈ I, F i x y) (n^I.card) := by
  induction I using Finset.induction_on with
  | empty => simpa using (const (X := X) (Y := Y) (1:ℝ))
  | @insert i I hi ih =>
    simp_rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end TwoThirds.Factors

open TwoThirds

theorem BobProtocol.factors {f : X → Y → ℝ} (h : BobProtocol f n) : Factors f (2^n) := by
  induction h with
  | leaf v n =>
    simpa only [one_mul] using (Factors.outer (fun _ : X => 1) v).relax
      (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^n)
  | alice q F n _ ih =>
    let a (i : Bool) (x : X) : ℝ := if q x = i then 1 else 0
    have h (i) := ((Factors.outer (a i) (fun _ : Y => 1)).mul (ih i))
    have he := (h true).add (h false)
    simp only [one_mul,mul_one,← two_mul,← pow_succ'] at he
    convert he using 1
    funext x y
    cases hq : q x <;> simp [a,hq]
  | bob q F n _ ih =>
    let a (i : Bool) (y : Y) : ℝ := if q y = i then 1 else 0
    have h (i) := ((Factors.outer (fun _ : X => 1) (a i)).mul (ih i))
    have he := (h true).add (h false)
    simp only [one_mul,← two_mul,← pow_succ'] at he
    convert he using 1
    funext x y
    cases hq : q y <;> simp [a,hq]

namespace Ordered

def delta {E : Type} [AddCommGroup E] (s : ℕ → X → Y → E) (l r : ℕ) (x : X) (y : Y) := s r x y - s l x y

def size (m c : ℕ) := Nat.clog 2 (2+m) + c

lemma size_bound (h : size m c ≤ d) : (2+m)*2^c ≤ 2^d := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [size,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)

lemma size_pos (m c : ℕ) : 1 ≤ size m c := by
  have hh := size_bound (le_refl (size m c))
  have hc : 2+m ≤ (2+m)*2^c := Nat.le_mul_of_pos_right _ (by positivity)
  by_contra! he
  rw [show size m c = 0 by omega,pow_zero] at hh
  omega

lemma time_bound (h : size m c ≤ d) : m+2 ≤ 2^d :=
  le_trans (by rw [Nat.add_comm]; exact Nat.le_mul_of_pos_right _ (by positivity))
    (size_bound h)

lemma Steps.sum (h : Steps s m c) (hb : l+n ≤ m) :
    Factors (delta s l (l+n)) (n*2^c) := by
  induction n with
  | zero =>
    rw [zero_mul,Nat.add_zero,show delta s l l = fun _ _ => 0 from funext fun _ => funext fun _ => sub_self _]
    exact Factors.zero
  | succ n ih =>
    rw [Nat.succ_mul]
    have ha := (ih (by omega)).add (h (l+n) (by omega)).factors
    convert ha using 1
    funext x y
    simp only [delta,← Nat.add_assoc]
    ring

theorem Steps.delta (h : Steps s m c) (hd : size m c ≤ d) (hl : l ≤ m) (hr : r ≤ m) :
    Factors (Ordered.delta s l r) (2^d) := by
  have hf (i j : ℕ) (hi : i ≤ j) (hj : j ≤ m) : Factors (Ordered.delta s i j) (2^d) := by
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact (h.sum hj).relax ((Nat.mul_le_mul_right _ (show p ≤ 2+m by omega)).trans (size_bound hd))
  rcases le_total l r with hh|hh
  · exact hf l r hh hr
  convert (hf r l hh hl).scale (-1) using 1
  funext x y
  simp [Ordered.delta]

end Ordered
end LogRank
