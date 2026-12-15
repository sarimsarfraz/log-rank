module
public import LogRank.DyadicSquare.Truncate

/-!
# Two sufficient conditions for a signed square lower bound
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- The kernel for the alternative pairing of the four factors
is positive on vectors supported on the corresponding overlap. -/
def KernelPositive (p w : Law G) (N : ℕ) : Prop :=
  ∀ h : G, h ≠ 0 → ∀ v : G → ℝ, (∀ a, v a ≠ 0 → 0 < p a ∧ 0 < p (a+h)) →
    0 ≤ ∑ a, ∑ b, k w N h (a+b)^2 * v a * v b

/-- On any two supported decompositions, the crossed weight lies
between the product of their weights and one. -/
def SplitSandwich (p w : Law G) (N : ℕ) : Prop :=
  ∀ t a h : G, 0 < p a → 0 < p (t-a) → 0 < p (a+h) → 0 < p (t-(a+h)) →
    k w N a (t-a) * k w N (a+h) (t-(a+h)) ≤ k w N h (t-h) ∧ k w N h (t-h) ≤ 1

/-- Conditional negative definiteness on a group of exponent two. -/
def NegativeType (d : G → ℝ) : Prop :=
  ∀ v : G → ℝ, (∑ a, v a) = 0 → (∑ a, ∑ b, d (a+b) * v a * v b) ≤ 0

/-- A finite nonnegative combination of binary cut functions. -/
def CutPrice (d : G → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (χ : I → G → ℝ),
    (∀ i, 0 ≤ c i) ∧ (∀ i a, χ i a = 1 ∨ χ i a = -1) ∧
    (∀ i a b, χ i (a+b) = χ i a * χ i b) ∧
    ∀ a, d a = ∑ i, c i * (1 - χ i a)

namespace Cross

def weight (w : Law G) (N : ℕ) (t a : G) := k w N a (t-a)

def pair (u : G → ℝ) (t a : G) := u a * u (t-a)

def form (w : Law G) (N : ℕ) (u : G → ℝ) (t : G) :=
  ∑ a, ∑ h, weight w N t h ^ 2 * pair u t a * pair u t (a+h)

def square (w : Law G) (N : ℕ) (u : G → ℝ) (t : G) :=
  (∑ a, weight w N t a * pair u t a)^2

lemma weight_pos (w : Law G) (N : ℕ) (t a : G) : 0 < weight w N t a :=
  exp_pos _

end Cross
end LogRank.Dyadic
