module
public import LogRank.InverseProduct.RookBound
public import LogRank.InverseProduct.Planar

/-! Applications to full and order-preserving rook monoids. -/
@[expose] public section
noncomputable section
namespace LogRank
open Finset
open scoped Classical Pointwise


theorem planar_rook_polylog : InverseProduct.Rook.PlanarBound :=
  InverseProduct.Rook.planar inverse_aperiodic

end LogRank
