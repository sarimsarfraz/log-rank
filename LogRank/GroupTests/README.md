# From a small conditional mean to a forbidden finite coloring

Import `LogRank.GroupTests.Impossible`. The theorem
`LogRank.GroupTests.impossible X D hc` rules out a sequence of finite
character tables satisfying the hypotheses of
[`GroupClosure.Model`](../GroupClosure/Model.lean) when the cost of the
pair resampling data tends to zero along the ultrafilter
`GroupClosure.U`, which extends the cofinite filter.

This part of the argument is conditional on those data. For sign
functions, [`Table.cost_bound`](../GroupFourier/Cost.lean) proves the
numerical estimate for the Fourier construction. The conclusion here is
the contradiction in the inverse theorem. The deduction of decision
tree or protocol bounds is a separate step.

## Resampling and measurement

* [Data.lean](Data.lean) records a unit coefficient vector on every
  positive-weight label. Each regular incoming pair has a probability
  distribution of proposals, whose product characters agree with the
  original product. The proposals are mapped isometrically into one
  common target space. The cost is the probability of an irregular
  incoming pair plus the average squared norm of the conditional mean.
  [Weights.lean](Weights.lean) also charges failure of full joint image
  on the test subgroup.
* [Scalar.lean](Scalar.lean) and [Proposal.lean](Proposal.lean) use
  normalized characters to identify Gram matrices. The source features
  span as soon as the corresponding representation has full image on
  the subgroup. The graph construction in
  [Transport.lean](../TensorTest/Transport.lean) then gives a unique
  linear isometry taking these features to the tensor of vertex
  features. Only the source must span. In particular, the vertex
  representations restricted to the subgroup can be reducible.
* The same real probes are sampled once for all vertices. Every edge
  uses the restriction of this sample. On a disjoint union of two
  edges, the test applied to a pure tensor factors pointwise. For a
  proposed pair, `proposed_mul` proves this identity when its new
  supports have been identified. It uses global spanning for that
  proposal and equality of Gram matrices to deduce spanning on the
  subgroup from spanning of the target. The proposal itself needs no
  separate subgroup independence assumption.

## Finite tests with dimension-independent estimates

[`finite_tensor_tests`](../TensorTest.lean) uses finite probability
spaces throughout. For a tensor with entries in a real inner product
space, let its energy be the sum of squared norms of its entries.
The expected squared norm after contraction is at most this energy.
For positive energy the probability of a squared norm below a fixed
positive fraction of it can be made arbitrarily small. The fraction
depends on the requested error and the number of factors.

At level $j>0$, each block uses $j$ independent sign sums and $j$
independent coefficients uniform in $\{0,\ldots,j-1\}$. The second and
fourth moment inequalities for one sign sum imply that its squared
norm is at least a quarter of the energy with probability at least
$3/16$. If any one sum is this large, condition on the other coefficients.
At most one choice of the remaining coefficient can bring the output
within squared distance $1/32$ times the energy of any chosen center.
The resulting error is at most $(13/16)^j + 1/j$.

[Sequence.lean](../TensorTest/Sequence.lean) adds independent blocks
with scales $s_j=2^{-j}/j^2$. The second moments stay bounded, and
the estimate for block $j$ persists at every later stage by conditioning
on the remaining blocks. For at most $k$ factors,
`tensor_block_estimate` gives the squared threshold
$(s_j^2/32)^k/2$ and error $k((13/16)^j+1/j)$. The same sequence
therefore works at every fixed tolerance used in the induction.

## Positive refinements and simultaneous phases

1. [Family.lean](Family.lean) maximizes the available family of
   size-$k$ edges over all large refinements, then chooses one
   representative label for each. A finite intersection of the
   witnessing subgroups is admissible. Further refinement gives full
   image on this intersection simultaneously. All subsequent phase
   tests use this **one fixed subgroup**.
2. [Sequence.lean](Sequence.lean) starts with a test event of probability
   at least $1/2$ on each retained visible input. All stored scalars
   are nonzero on this event. The arbitrary value of `phase 0` has
   no effect.
3. [Fuse.lean](Fuse.lean) and [Change.lean](Change.lean) use
   [`group_phase_fusion`](../GroupFusion.lean). If the old test event
   has probability at least $α$, take a probe radius $u>0$ with
   small-ball error at most $α/8$. On an eligible row, the probability
   of retaining the old event and separating the two product phases
   by distance at least one is at least $(u α/8)^2-ρ$, where $ρ$ is
   the squared norm of the conditional mean. This is an integrated
   estimate over probes and proposals. It makes no conditional
   independence assumption about the old event. A list test on
   **each** proposed label bounds the aggregate mass of light atoms.
   This step works even when multiplication of characters cannot be
   cancelled.
4. [Process.lean](Process.lean) uses [repartition](../GroupClosure/Repartition.lean)
   to find the new supports and their character equations. Maximality
   of the family places both supports among the old edges. Two
   applications of `Piece.unique` match the proposed labels to the
   stored ones on a further large refinement. This lets us evaluate
   the new phases with the original fixed probes and subgroup. The
   result retains all previous constraints with a new positive
   uniform lower bound. Finite induction over all pairs gives one
   index, input and probe sample passing every constraint.
5. [Impossible.lean](Impossible.lean) starts with enough independent
   copies of a maximal support and applies
   [`ramsey_embedded`](../Embedded.lean) to the resulting deterministic
   phases. The embedding allows unused ambient coordinates.

## Checking this part

From the project root, run `lake build LogRank.GroupTests.Impossible`.
After importing that module, `#print axioms LogRank.GroupTests.impossible`
lists `propext`, `Classical.choice` and `Quot.sound`. See the project
status for the scope of the full kernel replay.
