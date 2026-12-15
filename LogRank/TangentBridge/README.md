# From tangent rectangles to a protocol

[Main](Main.lean) proves `bound` from the existence of one threshold
exponent N for [Rectangles](../TangentBalance/Spec.lean).

For a rank r in any injective real encoding let t = log(2+r).
[Parameters](Parameters.lean) takes

    c = 1/(N+2),    A = 100 · 11^N,
    K = exp(A t^(1−c)),    D = ⌈t^c⌉ + 2.

Since t ≥ 1/2, both t^c and t^(1−c) are at least 1/2. Thus 2+D ≤ 11 t^c,
(2+D)^N ≤ log K and r+2 ≤ K^D for every rank, including zero. The
same rectangle parameters work on every submatrix. The existing
[peeling argument](../ScaleBridge/Peeling.lean) yields protocol cost
at most K^5. The [heavy branch argument](../ScaleBridge/Heavy.lean)
gives a monochromatic rectangle of mass at least 2^(−K^5) for any
joint law. Both bounds use the same constants C = 5A and c.
