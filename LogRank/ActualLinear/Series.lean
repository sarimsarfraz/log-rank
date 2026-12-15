module

public import LogRank.ActualLinear.Factors
public import LogRank.ActualLinear.Spec

/-!
# Tests for subdirect products and successive quotients
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualLinear
open Matrix.SpecialLinearGroup Subgroup Finset
open scoped Classical Matrix MatrixGroups commutatorElement

variable {G : Type} [Group G] {P T : GroupProperty}

/-- The test on simple factors passes through any subdirect product and
then any homomorphic image. -/
theorem Layer.factors (h : Layer P G)
    (hp : ∀ (S : Type) [Group S] [Finite S], P S → OnFactors S T) :
    OnFactors G T := by
  obtain ⟨Q,I,_,_,_,S,_,q,hs,hq,hi,p,he⟩ := h
  have hall (i : I) : OnFactors (S i) T := by
    have : Finite (S i) := Finite.of_surjective _ (hq i)
    exact hp _ (hs i)
  exact (OnFactors.subdirect q hq hi hall).of_surjective p he

/-- Each quotient of a finite series can be checked independently. -/
theorem SeriesWith.factors [Finite G] (h : SeriesWith P G)
    (hp : ∀ (S : Type) [Group S] [Finite S], P S → OnFactors S T) :
    OnFactors G T := by
  obtain ⟨l,N,h₀,hl,hs⟩ := h
  have step (i : ℕ) (hi : i ≤ l) : OnFactors (N i) T := by
    induction i with
    | zero =>
      rw [h₀]
      exact OnFactors.of_solvable
    | succ i ih =>
      obtain ⟨hle,Q,_,p,hp',hk,hQ⟩ := hs i hi
      have : Finite Q := Finite.of_surjective p hp'
      refine OnFactors.extension p hp' ?_ (hp _ hQ)
      rw [hk]
      let e := (Subgroup.subgroupOfEquivOfLe hle).symm
      exact (ih (Nat.le_of_succ_le hi)).of_surjective e.toMonoidHom e.surjective
  have ht := step l le_rfl
  rw [hl] at ht
  let e := Subgroup.topEquiv (G := G)
  exact ht.of_surjective e.toMonoidHom e.surjective

theorem Piece.listed (h : Piece G) : OnFactors G ListedFactor := by
  rcases h with hs|⟨n,F,_,_,_,_,H,hH,p,hp⟩
  · exact OnFactors.of_solvable
  exact (listed_intermediate n F H hH).of_surjective p hp

theorem series_listed [Finite G] (h : SeriesWith (Layer Piece) G) : OnFactors G ListedFactor :=
  h.factors fun _ _ _ t => t.factors fun _ _ _ u => u.listed

theorem Piece.image {S : Type} [Group S] (h : Piece G) (p : G →* S) (hp : Function.Surjective p) :
    Piece S := by
  rcases h with hs|⟨n,F,_,_,_,_,H,hH,f,hf⟩
  · exact Or.inl (Group.isSolvable_of_surjective hp)
  exact Or.inr ⟨n,F,inferInstance,inferInstance,inferInstance,inferInstance,H,hH,p.comp f,
    hp.comp hf⟩

variable (n F : Type) [Fintype n] [DecidableEq n] [Field F] [Finite F]

theorem Piece.gl : Piece (GL n F) :=
  Or.inr ⟨n,F,inferInstance,inferInstance,inferInstance,inferInstance,⊤,le_top,
    (Subgroup.topEquiv (G := GL n F)).toMonoidHom,(Subgroup.topEquiv (G := GL n F)).surjective⟩

theorem Piece.sl : Piece (Matrix.SpecialLinearGroup n F) :=
  Or.inr ⟨n,F,inferInstance,inferInstance,inferInstance,inferInstance,
    Matrix.GeneralLinearGroup.det.ker,range_toGL_eq_ker_det.le,
    toGLKerEquiv.symm.toMonoidHom,toGLKerEquiv.symm.surjective⟩

theorem Piece.psl : Piece (Matrix.ProjectiveSpecialLinearGroup n F) :=
  (Piece.sl n F).image (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

theorem Piece.pgl : Piece (GL n F ⧸ center (GL n F)) :=
  (Piece.gl n F).image (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

#print axioms series_listed

end LogRank.ActualLinear
