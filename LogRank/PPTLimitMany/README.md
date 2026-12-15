# Uniform trace-norm limits with exact marginals

Import `LogRank.PPTLimitMany.Main` and open `LogRank.PPT`.

For fixed finite register types A, Bⱼ and retained position types Rⱼ, `Sites.uniform_exact A B R hε` gives a single threshold n for each ε > 0. Whenever all group sizes are at least n, every separately symmetric extension G and every tuple of ordered injections e admit a state W satisfying all three conclusions.

* W is a finite convex combination of products. Within a product term, every retained site of group j has the same state.
* The trace norm of the difference between the retained marginal and W is strictly less than ε. Here `traceNorm M` is the real trace of the positive square root of M†M.
* The marginal of W on A equals that of G. The marginal on any retained site of group j equals that of G on any original position of group j.

There is no rate in this result. It allows empty retained groups. The argument uses [PPTLayers](../PPTLayers/README.md) and is independent of the quantitative estimate in the fully PPT test norm.

## Uniformity

`Sites.uniform_open` proves that every open neighborhood of the product hull contains all sufficiently long retained marginals. A counterexample for every length would put a product mixture in the closed complement by `Sites.limit_any`. Applying this observation to the union of trace-norm balls around product mixtures gives `Sites.uniform_limit`, the statement without marginal constraints.

## Correcting one ensemble

`Correction.replace_mean` starts with states σᵢ, positive weights wᵢ of sum one, and mean ρ. It gives continuous choices of replacement states for every prescribed mean τ, keeping the same weights. The original states are recovered exactly at τ = ρ.

Let V be the inverse square root of ρ on its support and zero on its kernel. Let Q be the orthogonal projection onto the kernel. Each σᵢ vanishes there, by positivity and the strictly positive weights. Define

    Hᵢ = V σᵢ V + Q
    Uᵢ = √τ Hᵢ √τ.

The Hᵢ have weighted average I. The Uᵢ have weighted average τ and coincide with σᵢ at τ = ρ. Their individual traces can change. Set

    d = 1 + ∑ᵢ |tr Uᵢ − 1|
    σᵢ′ = Uᵢ / d + (1 − tr Uᵢ / d) τ.

Every coefficient of τ is nonnegative. The σᵢ′ have trace one, remain positive and still average to τ. This formula is continuous in the target even at rank changes. The only inverse on a support is taken at the fixed reference mean ρ.

## Applying the correction

`Sites.continuous_correction` fixes a finite positive-weight representation of each reference product mixture. It adjusts the spectator ensemble and each group ensemble independently, retaining their common weights. For nonempty groups it reads the target from one representative site. Symmetry makes every other position agree. For an empty group the old mean can be kept.

Every reference mixture is a fixed point of its own continuous correction. The set where its correction moves a matrix by less than ε in trace norm is open. Taking the union over the reference mixtures gives an open neighborhood of the full product hull. `Sites.uniform_open` now proves the stronger result.
