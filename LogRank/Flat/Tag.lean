module
public import LogRank.Flat.Spec

/-!
# Public endpoint messages and the compensating shifts

A message equal to zero means the side is long and the coordinate
lies at least twice the margin from either endpoint. Every nonzero
message determines the coordinate exactly. On an active dimension,
one party is at least twice the margin from both endpoints, so it
can absorb the other party's correction without leaving the interior.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open scoped Classical

variable {C r n m : ℕ}

def width (r : ℕ) := 100*(r+1)^2

def margin (r : ℕ) := 4*(r+1)^2

def alphabet (C r : ℕ) := (2*r)^(C+9)

lemma width_le (C : ℕ) (hr : 0 < r) : width r ≤ alphabet C r := by
  have hw : width r ≤ 400*r^2 := by unfold width; nlinarith
  have hp : 1 ≤ r^7 := Nat.one_le_pow _ _ hr
  calc
    _ ≤ 400*r^2 := hw
    _ ≤ 512*(1*r^2) := by simp; exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ 512*(r^7*r^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
    _ = (2*r)^9 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

lemma short_le (C : ℕ) (hr : 0 < r) : (2*r)^C ≤ alphabet C r :=
  Nat.pow_le_pow_right (by omega) (by omega)

lemma four_margin (r : ℕ) : 4 * margin r ≤ width r := by
  unfold margin width
  omega

def code (b a : ℕ) (x : Fin n) : ℕ :=
  if n ≤ b then x.val+1
  else if x.val < 2*a then x.val+1
  else if n ≤ x.val + 2*a then 2*a + (n-x.val)
  else 0

lemma code_le {b a : ℕ} (h : 4*a ≤ b) (x : Fin n) : code b a x ≤ b := by
  unfold code
  split_ifs <;> omega

lemma code_eq {b a : ℕ} {x y : Fin n} (he : code b a x = code b a y) (h : code b a y ≠ 0) :
    x = y := by
  apply Fin.ext
  unfold code at *
  split_ifs at * <;> omega

lemma code_far {b a : ℕ} {x : Fin n} (h : code b a x = 0) :
    b < n ∧ 2*a ≤ x.val ∧ x.val + 2*a < n := by
  unfold code at h
  split_ifs at h <;> omega

def tag (C : ℕ) (hr : 0 < r) (x : Fin n) : Fin (alphabet C r + 1) :=
  ⟨code (alphabet C r) (margin r) x,
    Nat.lt_succ_of_le (code_le ((four_margin r).trans (width_le C hr)) x)⟩

def hidden (C r : ℕ) (x : Fin n) : Prop := code (alphabet C r) (margin r) x = 0

def correction (a : ℕ) (x : Fin n) : ℤ :=
  if x.val < a then (a:ℤ) else if n ≤ x.val+a then -(a:ℤ) else 0

lemma correction_bounds (a : ℕ) (x : Fin n) :
    -(a:ℤ) ≤ correction a x ∧ correction a x ≤ a := by
  unfold correction
  split_ifs <;> omega

def active (C r : ℕ) (x : Fin n) (y : Fin m) : Prop := hidden C r x ∨ hidden C r y

lemma active.flip {x : Fin n} {y : Fin m} (h : active C r x y) : active C r y x := h.symm

lemma active.long {x : Fin n} {y : Fin m} (hr : 0 < r) (h : active C r x y)
    (had : (width r ≤ n ∧ width r ≤ m) ∨ (n ≤ (2*r)^C ∧ m ≤ (2*r)^C)) :
    width r ≤ n ∧ width r ≤ m := by
  rcases had with ht|⟨hn,hm⟩
  · exact ht
  rcases h with hx|hy
  · exact ((code_far hx).1.not_ge (hn.trans (short_le C hr))).elim
  · exact ((code_far hy).1.not_ge (hm.trans (short_le C hr))).elim

lemma known_eq {x x₀ : Fin n} {hr : 0 < r} (he : tag C hr x = tag C hr x₀)
    (h : ¬hidden C r x₀) : x = x₀ :=
  code_eq (congrArg Fin.val he) h

lemma hidden_far {x x₀ : Fin n} {hr : 0 < r} (he : tag C hr x = tag C hr x₀)
    (h : hidden C r x₀) : 2*margin r ≤ x.val ∧ x.val + 2*margin r < n :=
  (code_far (x := x) ((congrArg Fin.val he).trans h)).2

lemma hidden_zero {x : Fin n} (h : hidden C r x) : correction (margin r) x = 0 := by
  have := (code_far h).2
  unfold correction
  split_ifs <;> omega

lemma adjust {x x₀ : Fin n} {y₀ : Fin m} {hr : 0 < r} (he : tag C hr x = tag C hr x₀)
    (h : active C r x₀ y₀) (hn : width r ≤ n) :
    let z := (x.val:ℤ) + (correction (margin r) x₀ - correction (margin r) y₀)
    (margin r:ℤ) ≤ z ∧ z + margin r < n := by
  dsimp only
  by_cases hx : hidden C r x₀
  · rw [hidden_zero hx]
    have := hidden_far he hx
    have := correction_bounds (margin r) y₀
    omega
  rw [known_eq he hx,hidden_zero (h.resolve_left hx)]
  have := (four_margin r).trans hn
  unfold correction
  split_ifs <;> omega

end LogRank.Flat
