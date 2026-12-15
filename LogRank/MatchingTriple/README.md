# Reducing three perfect matchings to the cubic case

`LogRank.Matching.triple_bound` in [Main](Main.lean) proves
`CubicBound → TripleBound` with the same constant 20, for the
definitions in [Matching.Spec](../Matching/Spec.lean). The graph
is finite and loopless, with distinct edge labels allowed to have the
same two endpoints. Rank means the real span dimension of incidence
vectors of **all** perfect matchings. The cubic estimate is the only
external mathematical premise of this reduction.

[Base](Base.lean) shows that if every reduced perfect matching lifts
to an original one after restricting the edge coordinates, the reduced
rank is no larger. When every vertex is rainbow, removing the unused
edge labels produces the required cubic graph immediately.

At a nonrainbow vertex, two of the three colors select the same edge
e with endpoints v,w. [Fork](Fork.lean) chooses the third matching's
edges a,b incident to v,w respectively. If a = b the pair of vertices
is isolated in the three-color union. Otherwise the other endpoints of
a,b are distinct, since those edges are in a common matching.

[Shrink](Shrink.lean) removes v,w. It discards unused labels, e and b.
When a and b differ the retained label a now joins their other endpoints.
This produces a loopless multigraph even when the new edge is parallel
to an old edge. [Project](Project.lean) shows that redirecting b to a
preserves incident-edge counts at the surviving vertices for each color
and for their union. Thus the reduced colors remain perfect and the
number of rainbow vertices is unchanged.

[Extend](Extend.lean) lifts every matching of the reduced graph. If it
uses a, take both original edges a,b. Otherwise take e. These rules
also handle isolated pairs and triples of identical matchings.
[Main](Main.lean) inducts on the number of vertices, with the rank
comparison at every step. No enumeration or component structure theorem
is used.
