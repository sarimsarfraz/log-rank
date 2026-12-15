module
public import LogRank.MonoidRows.Rows

/-!
# The algebraic witness from duplicating an input

Use this witness at a weak position to compare the two embeddings
into the representation of the enlarged total. The predicate Good
will express irreducibility in the character monoid.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [AddCommMonoid G] [Fintype I] [DecidableEq I]

def Local (Good : G → Prop) (i : I) (X : I → G) (a w : G) : Prop :=
  ∃ x' w' : G, rest X i + x' = a + w' ∧ w + x' = w' + X i ∧ Good ((∑ j, X j) + x')

variable [Fintype G]

/-- The joint conclusion for one output at position j. -/
def Usable (η : Law G) (K : ℝ) (Good : G → Prop) (dec : G → G → G)
    (j : I) (t : (I → G) × (I → G)) : Prop :=
  Good (∑ i, t.1 i) ∧ dec (t.2 j) (∑ i, t.1 i) = rest t.2 j ∧
    ∀ i ∉ J η K t.1 (t.2 j), Local Good i t.1 (t.2 j) (rest t.2 j)

end LogRank.MonoidRows
