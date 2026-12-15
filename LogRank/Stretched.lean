module

public import LogRank.Stretched.Sign.Covers
public import LogRank.Stretched.Inverse

/-!
# Stretched exponential communication bounds

Explicit parity-tree, bit-weighted character-tree and communication
bounds for sign functions. The cover estimates also allow nonabelian
ambient groups.
-/
public section
namespace LogRank

theorem xor_stretched : XorStretched :=
  Stretched.Sign.xor stretched_threshold

theorem abelian_stretched : AbelianStretched :=
  Stretched.Sign.abelian stretched_threshold

theorem abelian_cover_stretched_on : AbelianCoverStretchedOn :=
  Stretched.Sign.cover_on abelian_stretched

theorem abelian_cover_stretched : AbelianCoverStretched :=
  Stretched.Sign.cover abelian_stretched

end LogRank
