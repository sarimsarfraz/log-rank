# Choosing the parameters of the arity recurrence

[The statement](../TangentArity/Choice.lean) puts the constants before
the input dimension, the concentration parameter K, and the tensor
length n. [The proof](Main.lean) chooses one polynomial degree for
the maximum arity and number of copies, a common exponent for the two
logarithmic thresholds, and 1200 for the power in the product overlap
bound. These constants are sufficient. No optimality is claimed.

Write r = D/e and E = (10⁶(r+1))⁶. At level t the scale is
S = (100 n)ⁱ with i = 20001000ᵗ. The gain is s = (3/2)ᵗ.
[Levels](Levels.lean) stops at the first N with gain at least 640 E.
The inequality i ≤ s⁵⁰ bounds the last index by a fixed power of
2+r. [Height](Height.lean) and [Start](Start.lean) choose the
thresholds for the initial n and K, including the effect of replacing
K by Kᵉ. [Schedule](Schedule.lean) checks all levels through N.
The bound on the number of copies includes the necessary extra
copy in m+1.

[Soft](Soft.lean) checks the product loss for each group count j ≥ 2.
If 100 j ≤ s/10000 then the factor Z = S^(s/10000) pays the loss.
Otherwise i ≤ (10⁶ j)⁵⁰ so the exponent j^1200 on n suffices.
[Payment](Payment.lean) pays for Z, the number of levels and
the clipping terms within the recurrence allowance. [Length](Length.lean)
checks both limits on the second tensor length.

[Budget](Budget.lean) incorporates the [spectral cuts](../TangentCuts/README.md)
and obtains the complete list of inequalities at every step. Separately,
[Pair](Pair.lean) shows how to take common thresholds after
[small-factor selection](../TangentFactor/README.md). Increasing the
overlap exponent only weakens the required product bound. This uses
the first threshold to prove that n is at least one.
