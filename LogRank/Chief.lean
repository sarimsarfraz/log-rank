module
public import LogRank.Chief.Residual
public import LogRank.Chief.Cover
public import LogRank.Chief.Plan

/-!
# Chief series and local lifts

The normal series argument is independent of any classification of
the individual factors. Given the hypotheses in `Chief.Plan`,
`Plan.series` constructs the complementary constraints,
`Plan.protect` controls the earlier actions, and
`Series.evaluation_surjective` gives the product parametrization.
-/
