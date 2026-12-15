module
public import LogRank.Inventory.Balance
public import LogRank.Stretched.Catalog

/-!
# The polynomial of strong positions

The label on a parent set is the sum over all letters with exactly that
parent set, weighted by the one-coordinate posterior and twisted by a
common character. Restricting to `sets I D` discards higher degrees.
The exponent of a variable in the square is 0, 1 or 2, and is therefore
encoded faithfully by a residue modulo four.
-/

@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]

def poly (η : Law G) (K : ℝ) (σ χ : G → ℂ) (x : I → G) (s : Finset I) : ℂ :=
  ∑ a with Rows.J η K x a = s, (Rows.p η (Fintype.card I) (∑ i, x i) a : ℂ) * σ a * χ a

def squareMass (S : Finset (Finset I)) (a : Finset I → ℂ) : ℝ :=
  ∑ z : I → ZMod 4, ‖∑ e ∈ S ×ˢ S with Inventory.code e = z, a e.1 * a e.2‖

end LogRank.Stretched
