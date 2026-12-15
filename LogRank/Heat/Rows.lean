module
public import LogRank.Heat.WeakSpec
public import LogRank.Heat.Noise

/-!
# The canonical two-row experiment

Draw X from the product law and draw Y independently from that law
conditioned to have X's sum. The displayed probability formulas use
zero for impossible totals.
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat.Rows
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] (η : Law G)

def p (n : ℕ) (q a : G) : ℝ :=
  η a * η.walk (n-1) (q-a) / η.walk n q

def b (n : ℕ) (q a c : G) : ℝ :=
  η a * η c * η.walk (n-2) (q-a-c) / η.walk n q

def F (n : ℕ) (u a : G) : ℝ := η.E fun z => p η n (u+z) a

def gap (n : ℕ) (q : G) : ℝ :=
  ∑ a, ∑ c, |b η n q a c - p η n q a * p η n q c|

def J {I : Type} [Fintype I] (K : ℝ) (x : I → G) (a : G) : Finset I :=
  univ.filter fun i => F η (Fintype.card I) ((∑ j, x j) - x i) a < K ^ (-(1/50:ℝ))

def draw (I : Type) [Fintype I] [DecidableEq I] : Law ((I → G) × (I → G)) :=
  (η.samples I).joint (posterior (η.samples I) (fun x => ∑ i, x i))

variable (I : Type) [Fintype I] [DecidableEq I]

theorem E_draw (f : ((I → G) × (I → G)) → ℝ) :
    (draw η I).E f = (η.samples I).E (fun x =>
      (posterior (η.samples I) (fun y => ∑ i, y i) x).E (fun y => f (x,y))) :=
  E_joint _ _ _

theorem draw_swap (x y : I → G) : draw η I (x,y) = draw η I (y,x) :=
  balance (η.samples I) (fun x => ∑ i, x i) x y

theorem coupling : Coupling η (draw η I) Prod.fst Prod.snd := by
  constructor
  · apply ext_E
    intro f
    rw [E_push,E_draw]
    simp
  · apply ext_E
    intro f
    rw [E_push,E_draw]
    exact E_posterior _ _ _
  · rintro ⟨x,y⟩ hxy
    let s (x : I → G) := ∑ i, x i
    have hx := pos_of_mul_pos_left hxy ((posterior (η.samples I) s x).nn y)
    have hy := pos_of_mul_pos_right hxy ((η.samples I).nn x)
    exact ((posterior_pos_iff (η.samples I) s hx y).mp hy).2.symm

end LogRank.Heat.Rows
