module
public import LogRank.Switching.Basic

/-!
# Switching registers by successive differences

Store a list of terms representing the most recent difference of F.
Two consecutive differences together update the inactive register.
This uses one public choice of active register for each prefix.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

variable {f : X → Y → Bool}

/-- A formula for F(p+g)-F(p), where p and g come from original columns. -/
structure Expansion (f : X → Y → Bool) where
  F : ℝ → ℝ
  zero : F 0 = 0
  count : ℕ → ℕ
  ok : (X → Bool) → Prop
  terms : List (Atom X Y) → Atom X Y → List (Atom X Y)
  len : ∀ G g, (terms G g).length = count G.length
  good : ∀ G g, (∀ a ∈ G, Original f a.test) → Original f g.test →
    ∀ a ∈ terms G g, ok a.test
  step : ∀ G g x y, value (terms G g) x y =
    F (value G x y + g.eval x y) - F (value G x y)

def lag (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => d n

def lengthCost (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lengthCost d n + (lag d n + d n) + 1

namespace Expansion
variable {D : Expansion f} {G H : List (Atom X Y)} {L : List (Move X Y)} {b : Bool}

def admissible (D : Expansion f) (a : Move X Y) : Prop :=
  if a.axis = .p then Original f a.term.test else D.ok a.term.test

/-- The current active register contains F(p), and adding the
pending terms H to the inactive one would make it agree. -/
structure State (D : Expansion f) (G : List (Atom X Y)) (L : List (Move X Y))
    (b : Bool) (H : List (Atom X Y)) : Prop where
  len : L.length = lengthCost D.count G.length
  old : H.length = lag D.count G.length
  count : writes L = G.length
  moves : ∀ a ∈ L, D.admissible a
  terms : ∀ a ∈ H, D.ok a.test
  tracked : Tracked D.F L
  active : Active D.F L b
  current : ∀ x y, point L x y .p = value G x y
  inactive : ∀ x y, point L x y (reg (!b)) + value H x y = D.F (value G x y)

lemma initial (D : Expansion f) : State D [] [] false [] := by
  constructor <;> simp [lag,lengthCost,writes,Tracked,Active,point,D.zero,value]

def advance (D : Expansion f) (G : List (Atom X Y)) (L : List (Move X Y))
    (b : Bool) (H : List (Atom X Y)) (g : Atom X Y) : List (Move X Y) :=
  L ++ prep b (H ++ D.terms G g) ++ [⟨.p,g⟩]

lemma State.extend (h : State D G L b H) (hG : ∀ a ∈ G, Original f a.test)
    (g : Atom X Y) (hg : Original f g.test) :
    State D (G ++ [g]) (D.advance G L b H g) (!b) (D.terms G g) := by
  have hp (x y) : point (D.advance G L b H g) x y .p = value (G ++ [g]) x y := by
    simp [advance,point_append,point_single,prep_point,(reg_ne _).symm,Move.inc,
      h.current,value_append,value_single]
  have ha : Active D.F (D.advance G L b H g) (!b) := by
    intro x y
    rw [hp]
    simp only [advance,point_append,point_single,prep_point,ite_true,Move.inc,
      value_append,value_single,D.step]
    simp [reg_ne,← add_assoc,h.inactive]
  have ht := D.good G g hG hg
  refine ⟨?_,?_,?_,?_,ht,(h.tracked.prep h.active _).last ha,ha,hp,?_⟩
  · simp [advance,prep,h.len,D.len,h.old,lengthCost,Nat.add_assoc]
  · simp [D.len,lag]
  · rw [advance,writes_append,writes_append,h.count,prep_writes]
    simp [writes]
  · intro a hmem
    rw [advance,List.mem_append,List.mem_append,List.mem_singleton] at hmem
    rcases hmem with (hm|hm)|rfl
    · exact h.moves a hm
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      simp only [admissible,reg_ne,ite_false]
      exact (List.mem_append.mp hq).elim (h.terms q) (ht q)
    exact hg
  intro x y
  simp [Bool.not_not,advance,point_append,point_single,prep_point,reg_ne_other,
    Move.inc,reg_ne,h.active x y,h.current,value_append,value_single,D.step]

theorem realize (D : Expansion f) (G : List (Atom X Y))
    (h : ∀ g ∈ G, Original f g.test) :
    ∃ L b H, State D G L b H := by
  induction G using List.reverseRecOn with
  | nil => exact ⟨_,_,_,initial D⟩
  | append_singleton G g ih =>
    have hg := h g (by simp)
    have hG (q) (hq : q ∈ G) := h q (List.mem_append_left _ hq)
    obtain ⟨L,b,H,hs⟩ := ih hG
    exact ⟨_,_,_,hs.extend hG g hg⟩

theorem compile [Fintype X] [Fintype Y] (D : Expansion f) :
    ∃ L : List (Move X Y), L.length = lengthCost D.count (rank f) ∧
      writes L = rank f ∧ (∀ a ∈ L, D.admissible a) ∧
      Tracked D.F L ∧ ∀ x y, point L x y .p = bit (f x y) := by
  obtain ⟨G,hg,ho,he⟩ := columns f
  obtain ⟨L,b,H,hs⟩ := D.realize G ho
  exact ⟨L,hs.len.trans (congrArg _ hg),hs.count.trans hg,hs.moves,hs.tracked,
    fun x y => (hs.current x y).trans (he x y)⟩

end Expansion
end LogRank.Switching
