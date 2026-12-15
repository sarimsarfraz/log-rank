module
public import LogRank.Switching.Square

/-!
# Cubic preparation with products of three original columns

The identity (p+g)^3-p^3 = 3g p (p+g) + g^3 gives exactly
n(n+1)+1 terms for the difference following n original columns.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

/-- All pairwise products of two lists. -/
def products (A B : List (Atom X Y)) : List (Atom X Y) :=
  A.flatMap fun a => B.map (mul 1 a)

lemma products_length (A B : List (Atom X Y)) :
    (products A B).length = A.length * B.length := by
  induction A with
  | nil => simp [products]
  | cons a A ih =>
    change (B.map (mul 1 a) ++ products A B).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

lemma products_value (A B : List (Atom X Y)) (x : X) (y : Y) :
    value (products A B) x y = value A x y * value B x y := by
  induction A with
  | nil => simp [products,value]
  | cons a A ih =>
    change value (B.map (mul 1 a) ++ products A B) x y = _
    rw [value_append,value_mul,ih,one_mul]
    simp [value,add_mul]

def TripleTest (f : X → Y → Bool) (q : X → Bool) :=
  ∃ i j k, ∀ x, q x = (f x i && (f x j && f x k))

lemma triple_test {f : X → Y → Bool} (c : ℝ) {g a b : Atom X Y}
    (hg : Original f g.test) (ha : Original f a.test) (hb : Original f b.test) :
    TripleTest f (mul c g (mul 1 a b)).test := by
  obtain ⟨i,hi⟩ := hg
  obtain ⟨j,hj⟩ := ha
  obtain ⟨k,hk⟩ := hb
  exact ⟨i,j,k,fun x => by simp [mul,hi,hj,hk]⟩

def cube (f : X → Y → Bool) : Expansion f where
  F p := p^3
  zero := by norm_num
  count n := n*(n+1)+1
  ok := TripleTest f
  terms G g := ((products G (G ++ [g])).map (mul 3 g)) ++ [mul 1 g (mul 1 g g)]
  len G g := by simp [products_length]
  good G g hG hg a hm := by
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      obtain ⟨b,hb,hbu⟩ := List.mem_flatMap.mp hu
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hbu
      apply triple_test 3 hg (hG b hb)
      rcases List.mem_append.mp ha with ha|ha
      · exact hG a ha
      rwa [List.mem_singleton.mp ha]
    rw [List.mem_singleton.mp hm]
    exact triple_test 1 hg hg hg
  step G g x y := by
    rw [value_append,value_mul,products_value,value_append,value_single,value_single,
      mul_eval,mul_eval]
    ring

lemma length_cube (n : ℕ) : lengthCost (fun m => m*(m+1)+1) n ≤ n^3+n := by
  induction n with
  | zero => simp [lengthCost]
  | succ n ih =>
    have h : lag (fun m => m*(m+1)+1) n ≤ n^2 := by
      cases n <;> simp [lag]
      nlinarith
    rw [lengthCost]
    nlinarith

theorem cubic_trace [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ L : List (Move X Y), L.length ≤ (rank f)^3 + rank f ∧ writes L = rank f ∧
      (∀ a ∈ L, if a.axis = .p then Original f a.term.test else TripleTest f a.term.test) ∧
      Tracked (fun p => p^3) L ∧ ∀ x y, point L x y .p = bit (f x y) := by
  obtain ⟨L,hl,hw,ha,ht,he⟩ := (cube f).compile
  exact ⟨L,hl.le.trans (length_cube _),hw,ha,ht,he⟩

end LogRank.Switching
