module
public import LogRank.InverseProduct.Unique
public import LogRank.InverseProduct.Encoding
public import LogRank.InverseProduct.Stretched

/-! No involution is required as input. The maximal groups are characterized internally. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


open MixedAnd

theorem bare_reduction (hr : EncodedReduction) : BareReduction := by
  intro a ha S _ _ hs f C r h
  let _ := hs.structureOn
  let _ := hs.laws
  apply hr a ha S f C
  exact fun e => h _ _ (max_embedding e)

theorem bare_aperiodic (hr : Aperiodic) : BareAperiodic := by
  intro S _ _ hs h f
  let _ := hs.structureOn
  let _ := hs.laws
  apply hr S _ f
  intro e
  exact ⟨fun x y => MaxGroup.ext ((h _ _ e.sq x.member).trans (h _ _ e.sq y.member).symm)⟩

theorem bare_iff_polylog : BarePolylog ↔ InversePolylog := by
  constructor
  · rintro ⟨B,k,h⟩
    exact ⟨B,k,fun S _ _ _ _ => h S (unique_inverse S)⟩
  rintro ⟨B,k,h⟩
  refine ⟨B,k,?_⟩
  intro S _ _ hs
  let _ := hs.structureOn
  let _ := hs.laws
  exact h S

theorem bare_iff_stretched : BareStretched ↔ Stretched := by
  constructor
  · rintro ⟨A,hA,h⟩
    exact ⟨A,hA,fun S _ _ _ _ => h S (unique_inverse S)⟩
  rintro ⟨A,hA,h⟩
  refine ⟨A,hA,?_⟩
  intro S _ _ hs
  let _ := hs.structureOn
  let _ := hs.laws
  exact h S

theorem bare_polylog_equivalence (hm : Mixed) : BarePolylog ↔ GroupPolylog :=
  bare_iff_polylog.trans (polylog_equivalence hm)

theorem bare_stretched_equivalence (hm : Mixed) : BareStretched ↔ FiniteGroupTwoThirds :=
  bare_iff_stretched.trans (stretched_equivalence hm)

end LogRank.InverseProduct
