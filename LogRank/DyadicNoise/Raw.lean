module
public import LogRank.DyadicNoise.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The finite sums defining the objective on unconstrained mass arrays. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

namespace Raw

def walk (x : G → ℝ) : ℕ → G → ℝ
  | 0 => (Law.atom (0 : G)).mass
  | n+1 => fun z => ∑ y, x y * walk x n (z-y)

def ent (x : G → ℝ) := -(∑ z, x z * log (x z))

def cost (x : G → ℝ) (a : G) := ∑ z, x z * (log (x z) - log (x (z+a)))

def avg (x : G → ℝ) (N : ℕ) (a : G) :=
  (∑ i ∈ range N, cost (walk x (2^i)) a) / (N : ℝ)

def total (p : Law G) (x : G → ℝ) (N : ℕ) := ∑ a, p a * exp (avg x N a)

def charge (x : G → ℝ) (N T : ℕ) (ε : ℝ) :=
  ε / 2 * ent (walk x (topTime N)) +
  ε / (2 * (T : ℝ)) * ent (walk x (T * topTime N))

def obj (p : Law G) (x : G → ℝ) (N T : ℕ) (ε : ℝ) := log (total p x N) + charge x N T ε

variable (p w : Law G) (N T : ℕ) (ε : ℝ)

lemma walk_law (n : ℕ) : walk w.mass n = (w.walk n).mass := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    rw [walk, ih, walk_succ]
    rfl

omit [AddCommGroup G] in
lemma ent_law : ent w.mass = w.H := rfl

lemma cost_law (a : G) : cost w.mass a = D w a := (D_eq w a).symm

lemma avg_law (a : G) : avg w.mass N a = price w N a := by
  simp only [avg, price, walk_law, cost_law]

lemma total_law : total p w.mass N = Z p w N := by
  simp only [total, Z, E, avg_law]

lemma charge_law : charge w.mass N T ε = fee w N T ε := by
  rw [charge, walk_law, walk_law, ent_law, ent_law, fee, walk_walk]

lemma obj_law : obj p w.mass N T ε = potential p w N T ε := by
  rw [obj, total_law, charge_law, potential]

lemma cont_walk (n : ℕ) (z : G) : Continuous (fun x : G → ℝ => walk x n z) := by
  induction n generalizing z with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [walk]
    exact continuous_finsetSum _ fun y _ => (continuous_apply _).mul (ih _)

lemma cont_sum {X I : Type} [TopologicalSpace X] {v : X} {f : I → X → ℝ}
    (s : Finset I) (h : ∀ i ∈ s, ContinuousAt (f i) v) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) v :=
  tendsto_finsetSum (f := f) (a := fun i => f i v) s h

variable {w}

lemma cont_ent (hw : ∀ z, 0 < w z) (n : ℕ) :
    ContinuousAt (fun x : G → ℝ => ent (walk x n)) w.mass := by
  by_cases hn : n = 0
  · subst n
    exact continuousAt_const
  have hp (z : G) : walk w.mass n z ≠ 0 := by
    rw [walk_law]
    exact (walk_pos hw (by omega) _).ne'
  exact (cont_sum _ fun z _ => (cont_walk n z).continuousAt.mul
    ((cont_walk n z).continuousAt.log (hp z))).neg

lemma cont_cost (hw : ∀ z, 0 < w z) (i : ℕ) (a : G) :
    ContinuousAt (fun x : G → ℝ => cost (walk x (2^i)) a) w.mass := by
  have hp (z : G) : walk w.mass (2^i) z ≠ 0 := by
    rw [walk_law]
    exact (dyadic_pos hw i z).ne'
  have hl (z : G) := (cont_walk (2^i) z).continuousAt.log (hp z)
  exact cont_sum _ fun z _ => (cont_walk _ z).continuousAt.mul ((hl z).sub (hl (z+a)))

lemma cont_obj (hw : ∀ z, 0 < w z) :
    ContinuousAt (fun x : G → ℝ => obj p x N T ε) w.mass := by
  have ha (a : G) : ContinuousAt (fun x => avg x N a) w.mass :=
    (cont_sum _ fun i _ => cont_cost hw i a).div_const _
  have ht : ContinuousAt (fun x => total p x N) w.mass :=
    cont_sum _ fun a _ => (ha a).rexp.const_mul (p a)
  have hz : total p w.mass N ≠ 0 := by rw [total_law]; exact (Z_pos _ _ _).ne'
  exact (ht.log hz).add (((cont_ent hw _).const_mul _).add ((cont_ent hw _).const_mul _))

end Raw
end LogRank.Dyadic
