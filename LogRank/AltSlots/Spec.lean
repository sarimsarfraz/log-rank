module

public import LogRank.Interaction.Clifford.Inertia

/-!
# Multiplicity spaces inside an isotypic summand
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {G A ι : Type} [Group G] [Fintype G] [Fintype A] [Fintype ι] [DecidableEq ι]
  {N : Subgroup G} (P : Table N A) (U : URep G ι) (a : A)

/-- Isometric embeddings of every copy of an irreducible N-type in U.
Their images are pairwise orthogonal, and together fill the type space. -/
structure Copies where
  J : Fin (P.multiplicity (U.restrict N) a) → Matrix ι (Fin (P.dim a)) ℂ
  inter : ∀ i, J i ∈ (U.restrict N).inter (P.rep a)
  orth : ∀ i j, (J i)ᴴ * J j = if i = j then 1 else 0
  complete : ∑ i, J i * (J i)ᴴ = projection P U a

/-- The first-slot projective action is trivial when conjugation by S is
invisible to the chosen N-type. -/
def Fixed [N.Normal] (S : Subgroup G) : Prop :=
  ∀ (s : S) (n : N), (P.rep a).mat (conjH N (s:G) n) = (P.rep a).mat n

/-- The action on the multiplicity space determines the action on each
embedded copy, in coordinates indexed by J. -/
def Acts (C : Copies P U a) (S : Subgroup G)
    (V : URep S (Fin (P.multiplicity (U.restrict N) a))) : Prop :=
  ∀ (s : S) j, U.mat (s:G) * C.J j = ∑ i, (V.mat s i j) • C.J i

end LogRank.AltSlots
