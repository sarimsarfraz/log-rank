module
public import LogRank.Flat.Corollaries
public import LogRank.Stretched

/-!
# Communication for partial translation signs

The exact finite quotient on the trimmed boxes is constructed in
`LogRank.Flat.Extension`. The communication estimates use the finite
abelian addition theorem only after this construction.
-/
public section
namespace LogRank.Flat

theorem box_stretched : BoxStretched :=
  boxes_of_abelian abelian_stretched

theorem square_box_stretched : SquareBoxStretched :=
  squares_of_abelian abelian_stretched

theorem hankel_stretched : HankelStretched :=
  hankel_of_squares square_box_stretched

theorem toeplitz_stretched : ToeplitzStretched :=
  toeplitz_of_hankel hankel_stretched

end LogRank.Flat
