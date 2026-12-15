module
public import LogRank.MonoidHeat.Spec

/-!
# The canonical two-row experiment

Draw X from the product law and draw Y independently from that law
conditioned to have X's sum. The displayed probability formulas use
zero for impossible totals.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommMonoid G] (η : Law G)

/-- Given a fresh label and the total, recover the remaining walk
except with small error. The decoder may depend on the length. -/
def Decoder (K : ℝ) : Prop :=
  ∀ n : ℕ, (n:ℝ) ≤ K^2 → ∃ dec : G → G → G,
    η.E (fun a => (MonoidHeat.walk η n).prob (fun w => dec a (a+w) ≠ w)) ≤ K ^ (-(8:ℝ))

def p (n : ℕ) (q a : G) : ℝ :=
  η a * (MonoidHeat.walk η (n-1)).prob (fun t => a+t = q) / MonoidHeat.walk η n q

def b (n : ℕ) (q a c : G) : ℝ :=
  η a * η c * (MonoidHeat.walk η (n-2)).prob (fun t => a+(c+t) = q) / MonoidHeat.walk η n q

def F (n : ℕ) (u a : G) : ℝ := η.E fun z => p η n (u+z) a

def gap (n : ℕ) (q : G) : ℝ :=
  ∑ a, ∑ c, |b η n q a c - p η n q a * p η n q c|

/-- Sum outside one coordinate, with no cancellation assumption. -/
def rest {I : Type} [Fintype I] [DecidableEq I] (x : I → G) (i : I) : G :=
  ∑ j ∈ univ.erase i, x j

def J {I : Type} [Fintype I] [DecidableEq I] (K : ℝ) (x : I → G) (a : G) : Finset I :=
  univ.filter fun i => F η (Fintype.card I) (rest x i) a < K ^ (-(1/50:ℝ))

def draw (I : Type) [Fintype I] [DecidableEq I] : Law ((I → G) × (I → G)) :=
  (η.samples I).joint (posterior (η.samples I) (fun x => ∑ i, x i))

variable (I : Type) [Fintype I] [DecidableEq I]

theorem E_draw (f : ((I → G) × (I → G)) → ℝ) :
    (draw η I).E f = (η.samples I).E (fun x =>
      (posterior (η.samples I) (fun y => ∑ i, y i) x).E (fun y => f (x,y))) :=
  E_joint _ _ _

theorem draw_swap (x y : I → G) : draw η I (x,y) = draw η I (y,x) :=
  balance (η.samples I) (fun x => ∑ i, x i) x y

theorem coupling : MonoidHeat.Coupling η (draw η I) Prod.fst Prod.snd := by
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

end LogRank.MonoidRows

