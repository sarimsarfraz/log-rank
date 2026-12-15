module
public import LogRank.Switching.Spec
public import LogRank.Fractional.Linear

/-!
# A decomposition into original columns and the semantics of moves
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

variable {f : X → Y → Bool}

def Original (f : X → Y → Bool) (q : X → Bool) : Prop :=
  ∃ j, ∀ x, q x = f x j

def value (G : List (Atom X Y)) (x : X) (y : Y) : ℝ :=
  (G.map fun g => g.eval x y).sum

lemma value_append (G H : List (Atom X Y)) (x : X) (y : Y) :
    value (G ++ H) x y = value G x y + value H x y := by
  simp [value]

lemma value_single (g : Atom X Y) (x : X) (y : Y) :
    value [g] x y = g.eval x y := by
  simp [value]

theorem columns [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ G : List (Atom X Y), G.length = rank f ∧ (∀ g ∈ G, Original f g.test) ∧
      ∀ x y, value G x y = bit (f x y) := by
  let M := Matrix.of fun x y => bit (f x y)
  obtain ⟨S,_,hs,h⟩ := Fractional.basis_exists M.transpose univ univ
  rw [Fractional.rankOn_univ,Matrix.rank_transpose] at hs
  choose c hc using fun y => h y (mem_univ _)
  let g (j : Y) : Atom X Y := ⟨fun x => f x j,fun y => c y j⟩
  refine ⟨S.toList.map g,by simp only [List.length_map,length_toList]; exact hs,?_,?_⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨j,fun _ => rfl⟩
  intro x y
  rw [value,List.map_map,sum_map_toList]
  simpa only [Function.comp_apply,g,Atom.eval,Matrix.transpose_apply,M,
    Matrix.of_apply,mul_comm] using (hc y x (mem_univ _)).symm

lemma point_append (L K : List (Move X Y)) (x : X) (y : Y) (j : Axis) :
    point (L ++ K) x y j = point L x y j + point K x y j := by
  simp [point]

lemma point_single (a : Move X Y) (x : X) (y : Y) (j : Axis) :
    point [a] x y j = a.inc x y j := by
  simp [point]

lemma writes_append (L K : List (Move X Y)) :
    writes (L ++ K) = writes L + writes K := by
  simp [writes]

lemma move_step (a : Move X Y) : BobProtocol a.inc 1 :=
  .alice a.term.test
    (fun b _ y j => if j = a.axis then bit b * a.term.coeff y else 0)
    0 fun b => .leaf (fun y j => if j = a.axis then bit b * a.term.coeff y else 0) 0

def path (L : List (Move X Y)) (i : ℕ) := point (L.take i)

lemma path_zero (L : List (Move X Y)) (x : X) (y : Y) : path L 0 x y = 0 := by
  funext j
  simp [path,point]

lemma path_steps (L : List (Move X Y)) : Ordered.VectorSteps (path L) L.length 1 := by
  intro i hi
  have he : (fun x y => path L (i+1) x y - path L i x y) = L[i].inc := by
    funext x y j
    rw [path,path,List.take_succ_eq_append_getElem hi,Pi.sub_apply,point_append,point_single,
      add_sub_cancel_left]
  rw [he]
  exact move_step _

variable {F : ℝ → ℝ} {L : List (Move X Y)} {b : Bool}

def Active (F : ℝ → ℝ) (L : List (Move X Y)) (b : Bool) : Prop :=
  ∀ x y, point L x y (reg b) = F (point L x y .p)

lemma Tracked.last {a : Move X Y} (h : Tracked F L) (ha : Active F (L ++ [a]) b) :
    Tracked F (L ++ [a]) := by
  intro i hi
  by_cases he : i ≤ L.length
  · rw [List.take_append_of_le_length he]
    exact h _ he
  have ht : i = (L ++ [a]).length := by simp only [List.length_append,List.length_singleton] at *; omega
  rw [ht,List.take_length]
  exact ⟨b,ha⟩

/-- Prepare only the inactive register. -/
def prep (b : Bool) (G : List (Atom X Y)) : List (Move X Y) :=
  G.map fun g => ⟨reg (!b),g⟩

lemma prep_point (b : Bool) (G : List (Atom X Y)) (x : X) (y : Y) (j : Axis) :
    point (prep b G) x y j = if j = reg (!b) then value G x y else 0 := by
  by_cases h : j = reg (!b) <;> simp [point,prep,Move.inc,h,value,Function.comp_def]

lemma prep_writes (b : Bool) (G : List (Atom X Y)) : writes (prep b G) = 0 := by
  cases b <;> simp [writes,prep,List.filter_map,Function.comp_def,reg,Axis.p,Axis.u,Axis.v]

lemma reg_ne (b : Bool) : reg b ≠ Axis.p := by cases b <;> simp [reg,Axis.p,Axis.u,Axis.v]
lemma reg_ne_other (b : Bool) : reg b ≠ reg (!b) := by cases b <;> simp [reg,Axis.u,Axis.v]

lemma Tracked.prep (h : Tracked F L) (ha : Active F L b) (G : List (Atom X Y)) :
    Tracked F (L ++ Switching.prep b G) := by
  intro i _
  by_cases he : i ≤ L.length
  · rw [List.take_append_of_le_length he]
    exact h _ he
  rw [List.take_append,List.take_of_length_le (le_of_not_ge he)]
  have ht (j : ℕ) : (Switching.prep b G).take j = Switching.prep b (G.take j) := by
    simp [Switching.prep]
  refine ⟨b,fun x y => ?_⟩
  simp [ht,point_append,prep_point,reg_ne_other,(reg_ne _).symm]
  exact ha x y

end LogRank.Switching
