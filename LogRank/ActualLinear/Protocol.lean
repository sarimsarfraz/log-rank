module

public import LogRank.ActualLinear.Series
public import LogRank.Degree.Listed
public import LogRank.StructuralSpec

/-!
# Rank-only deterministic protocols for finite matrix groups
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualLinear
open Matrix.SpecialLinearGroup Subgroup Finset
open scoped Classical Matrix MatrixGroups commutatorElement

variable {G : Type} [Group G]

lemma structural (h : OnFactors G ListedFactor) : OnFactors G StructuralFactor :=
  fun H hh S _ _ hn p hp => Or.inl (Or.inl (h H hh S hn p hp))

theorem Piece.structural (h : Piece G) : OnFactors G StructuralFactor :=
  ActualLinear.structural h.listed

theorem series_structural [Finite G] (h : SeriesWith (Layer Piece) G) :
    OnFactors G StructuralFactor :=
  structural (series_listed h)

theorem Piece.protocol (h : Piece G) : RankBound G :=
  fun f => listed_two_thirds G h.listed f

theorem product_two_thirds : ProductTwoThirds := by
  intro I _ S _ _ h _ f
  exact listed_two_thirds _ (OnFactors.pi S (fun i => (h i).listed)) f

theorem series_two_thirds : SeriesTwoThirds := by
  intro G _ _ h _ f
  exact listed_two_thirds _ (series_listed h) f

variable (n F : Type) [Fintype n] [DecidableEq n] [Field F] [Finite F]

theorem factors_gl : OnFactors (GL n F) StructuralFactor := structural (listed_gl n F)

theorem factors_sl : OnFactors (Matrix.SpecialLinearGroup n F) StructuralFactor :=
  structural (listed_sl n F)

theorem factors_pgl : OnFactors (GL n F ⧸ center (GL n F)) StructuralFactor :=
  structural (listed_pgl n F)

theorem factors_psl : OnFactors (Matrix.ProjectiveSpecialLinearGroup n F) StructuralFactor :=
  structural (listed_psl n F)

theorem linear_two_thirds : LinearTwoThirds := by
  intro n F _ _ _ _
  exact ⟨(Piece.gl n F).protocol,(Piece.sl n F).protocol,
    (Piece.pgl n F).protocol,(Piece.psl n F).protocol⟩

#print axioms factors_gl
#print axioms factors_sl
#print axioms factors_pgl
#print axioms factors_psl
#print axioms series_structural
#print axioms product_two_thirds
#print axioms series_two_thirds
#print axioms linear_two_thirds

end LogRank.ActualLinear
