module
public import LogRank.SimpleDegree.Exceptional.AlbertModel

/-! The cyclic composition induced by the split para-Cayley algebra. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F]


/-- Twist the two arguments of the para-octonion product by successive
powers of the field automorphism. -/
def twistedProduct (σ : F →+* F) (x y : Oct F) : Oct F :=
  octMul (octConj (octMap σ x)) (octConj (octMap σ (octMap σ y)))

/-- Linear isometries preserving the twisted product. The defining
automorphism for the triality group has order three. -/
def triality (σ : F →+* F) : Subgroup (Oct F ≃ₗ[F] Oct F) :=
  preserving F octNorm ⊓ algebraAutomorphisms F (twistedProduct σ)

end LogRank.Exceptional
