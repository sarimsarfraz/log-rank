# Independent audit of the stronger rate

[Equivalence](Equivalence.lean) proves both directions between the
[public claim](../../Challenge.lean) and each of the following statements.

* For a literal two-valued real matrix, the minimum worst-case cost is
  bounded at the rank of that very matrix. Every joint law admits the
  claimed rectangle with both sides nonempty.
* For a nonempty literal zero–one matrix, only the minimum communication
  bound is required.

The second statement recovers every injective real encoding since a
change of encoding increases the rank by at most one. The protocol
itself gives the rectangle. The [tree semantics](../PaperAudit/Equivalence.lean)
count the bits actually sent on each input, and allow arbitrary private
Boolean functions at the internal nodes.

[Transcript](Transcript.lean) independently defines messages by the
public bit history. The next speaker and a private Boolean function
are determined by that history, and a public decoder must output
the entry. Padding to a fixed length gives a protocol with the same
worst-case cost. The partition consists of the exact transcript fibers.
Counting their masses proves the joint-law claim for that partition.
The equivalence of statements is checked in the original universes.
Reindexing by finite ordinals gives the forward theorem at arbitrary
universes, with the rank unchanged.

[Main](Main.lean) proves the tangent rate is little-o of the scale
rate for *any* positive leading constants and any admissible saving.
Conversely, each fixed power of log(2+r) is little-o of the tangent
rate. That last comparison is between upper-bound functions and gives
no lower bound on communication complexity.
