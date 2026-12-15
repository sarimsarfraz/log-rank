# Adversarial audit

## Source scope

On 2026-12-13 UTC I inspected README.md, paper/subpower.tex, geometric/walsh-projection.md,
paper/xor.tex and its included paper/lifting.tex in the discovery workspace read-only.
The starting subpower draft has SHA-256
`61a50c617c05d63b0a17d4433b82a51d2e213dafc96bedfe1885783ec1b1c145`.
The lifting section has SHA-256
`d4a802333789846551e5482bf759b318c91e34ac5b68e7ee539197fa4cf37eec`.

The rank parameter is the full sign addition matrix's real rank. There is no
assumption permitting substitution of a submatrix's rank. The XOR theorem is
about finite binary spaces with arbitrary dimension. The general theorem in
the initial draft concerns abelian groups. At 02:26 a separate draft,
paper/groups.tex, was in progress with a proposed extension using a bound on
representation image size. That claim needs an independent check.

## Checks and proof obligations

* The rank argument is exact. Pivot reduction over the reals compares the
  ranks before and after complexification. The full character table and its
  transpose have full rank, so the two rank inequalities applied to the
  diagonal Fourier factor give equality.
* The protocol construction counts both transmissions. A character of order
  m takes values among the roots of X^m − 1, so m codewords suffice. Unused
  bit strings can receive arbitrary continuations. Order one costs zero bits.
* The cheap-branch proof needs access to original support representatives at
  every later level, even when a restricted character has lower order.
  Lifting a decision tree must keep track of permitted representatives.
* In the entropy and padding arguments the exponent must be independent of
  the tuple size and density bound. The threshold can depend on both. A
  prediction result with the quantifiers reversed would not suffice.
* In the finite closure argument, relabeling and reweighting must preserve
  every stored identity. Marginal domination alone does not imply product
  domination on two designated outputs. This is a proof obligation.
* The projection argument in paper/lifting.tex uses base-two logarithms.
  Natural logarithms in the final big-O bound require only a constant adjustment.

## Toolchain observations

A combined replay invocation with several target names exited with signal 11.
Replaying the same built modules in separate leanchecker processes exited
successfully. The verification procedure therefore uses one exact target
per process and records failures. A failed replay is never counted as a pass.

## Resolution of the primary claims, 2026-12-13 03:03 UTC

I found no counterexample or missing mathematical hypothesis in the three
requested bounds. The Lean proofs establish the closed statements in
Challenge.lean. They do not validate every assertion in the drafts, numerical
constants in informal arguments, citations, or priority.

### Semantics and rank

A tree is an inductively generated certificate of evaluation with a
worst-case budget. At an internal node each continuation computes a total
function on the original domain. Composing with the actual answer ignores
unreachable values. Only the constructor's query can select a continuation.
A protocol bit can depend on the sender's input and the previous path.
There is a single output per leaf. The root evaluates the given function on
the entire product domain. Binary dimensions start at zero, and no lower
bound on support is assumed in the theorem statements. Positivity follows
from inversion. Quantifying over every valid D includes a minimum protocol.

The Fourier coefficients use uniform averaging and complex conjugation.
The proof takes a transpose on one side of the Fourier factorization. Using
a conjugate transpose there would give a difference matrix. Rank over the
reals is compared to rank after scalar extension by diagonal reduction.
A single parity query is an additive map into ZMod 2, which is linear over
the prime field. The character tree measures bits using the additive order
in the dual group, whose addition multiplies values pointwise.

### Convolution and bounded dependence

* The rearrangement in Swap.lean is a substochastic kernel. Bad mass is at
  most four times the convolution norm. On a retained pair the total is
  preserved and the two phase products differ by at least one. The density
  bound of six holds jointly for the replacement pair.
* Entropy.summand_entropy has explicit threshold
  `(1 + 2 C (8d)^2)^8` and logarithmic coefficient
  `4(8d)^2 + 4(8d) + 16`. These suffice in place of the draft's constants.
  The threshold is independent of the number of draws. In CapacityTheorem
  the bound on essential inputs is chosen before the block size and density.
* The hidden positions are compared to product samples only for observables
  of the designated output and the total. The proof makes no inference of
  closeness between entire input and output tables. The guessing estimate
  uses the input table jointly with the hidden positions.
* A certificate in Certificate.lean stores successful completions by
  independent auxiliary variables. It supplies a lower bound on success
  for each visible input in the event, and an upper bound on the complete
  output law relative to a product. Fusion uses two such completions with
  a four-cycle averaging inequality. The joint estimate survives replacement
  and selection of a heavy pair. Separate marginal estimates would be
  insufficient here.

### A different closure argument

The sequence in Closure/Model.lean is obtained by negating the inverse
theorem at one fixed exponent. A free ultrafilter on natural numbers lets
the finite sample spaces vary while each experiment has a fixed coordinate
set. All refinements preserve a positive lower bound on the event probability
along that ultrafilter. The proof uses no uniformity in a growing exponent.

The formalization avoids the draft's maximization over decompositions into
indecomposable vertices. It fixes a total Z on independent copies. A piece
on J has a certified label on J and a complementary function on Jᶜ which
sums with it to Z on the current event. If two descriptions agree, a product
averaging lemma retains mass at least the square of the old mass and obtains
a description on the intersection of the two coordinate sets. Thus disjoint
pieces have a common remainder. Two labels on the same coordinates can
differ only by a constant on a positive refinement. A nonzero offset would
force mass at most `(C² + D²)/K`, tending to zero.

Every essential coordinate of the two old labels must be used by a new
pair. Otherwise the sum identity gives a predictor omitting that coordinate.
Each new label uses at most the maximal k, so a disjoint pair uses exactly
the same 2k coordinates. The finite family is saturated under refinements
before fixing representatives. Processing all disjoint pairs yields a
single realization with all phase inequalities simultaneously true.
Ramsey/Maximum.lean uses extremal incidence patterns on a homogeneous set.
The coloring has diameter strictly below 1/2 on the unit circle, so the
corresponding products are strictly less than one apart.

### Lifting and recursion

The independent Walsh proof fixes the projection error at r/8, enough
for the lifting statement. It gives a quotient with at most the restricted
Walsh rank plus r/8 occupied classes. A monochromatic rectangle supplies a
side of density at least 2^(-D) and rank at most (r+1)/2. For r ≥ 2 the
resulting count is at most 7r/8. Every further restriction inherits a
protocol with budget D. The one-frequency case has its own exit, since
rank one can describe a nonconstant sign character. The use of natural
logarithms is included in the actual bound.

In the subpower proof the auxiliary Queries predicate tracks which original
representatives are permitted. A cheap branch is turned into a batch that
shrinks support on every continuation. The support-order bound follows
from a rational numerator polynomial and primitive roots. No loss depending
on the ambient group order or on the number of nested restrictions occurs.

### Verification

The integrated build succeeded. A fresh replay of Solution and its imports
exited 0 at 03:03 UTC, including the three original target theorems. The
standalone scripts/Audit.lean check and the explicit printed axiom lists
agreed. The default verification procedure uses a single fresh target.

## Extensions, 2026-12-13 03:16 UTC

The unnormalized inverse theorem uses a minimum over finite subsets, including
the empty set, for the discarded mass. It handles the zero array separately.
Rounding the support exponent up to a natural number is legitimate because
the threshold K is at least two. The finite-range theorem uses sign indicators
of level sets. Polynomial interpolation bounds their Fourier supports in
terms of the original support and the number of distinct values. The rank
parameter is shifted by one to include the identically zero function.

A separate reduction uses an abelian group of commuting transformations
of the form z ↦ L(x) z R(x), where L(x) R(x) = x. It controls the lifted
rank by the fourth power of the original rank. In class two the existence
of square roots modulo the center suffices. Odd-order commutators imply
this property. Applying this argument without either a suitable factorization
or the square-root condition would leave a gap.

For general finite groups the reduction to cheap monochromatic cosets is
conditional. The existence of a complete finite family of unitary matrix
representations with orthonormal characters and sum of squared degrees
equal to the order of the group is proved separately by decomposition of
the regular representation. Neither result by itself supplies cheap cosets.
The integrated fresh kernel replay covering these extensions exited 0.

## Finite-group inverse theorem, 2026-12-13 03:32 UTC

The audit uses the text of paper/groups.tex with SHA-256
`73afc91848a663c1fb8306fc9880f12edfee54de302b5277cd7151c854490561`.
Lean proves the inverse assertion for the sum of the active degrees at most
K^d, a weaker assumption than requiring translation rank at most K^d. This
sum is bounded by real rank via an explicit diagonal compression. Rounding
the positive integer exponent up handles any real exponent at least one.

* Tensor products are keyed by their entire unnormalized characters.
  Characters may vanish, so general cancellation fails. The decoder only
  cancels on the kernel where the known factor is the positive dimension.
* Normalized matrix features have Gram kernel χ(gh⁻¹)/dim. The resulting
  contraction controls restrictions and products without choosing simultaneous
  decompositions. A regular pair has jointly full image. Its product belongs
  to one block and transports isometrically. For the conditional distribution
  given a product key the mean vector times the fiber mass is exactly that
  block of the retained sign square. The trivial block is included. The total
  cost, with irregular mass and squared conditional means, is at most
  4/K + 1/L².
* The closure uses ordinary labels and identities of normalized characters
  on intersections of kernels. It allows vertex factors to restrict reducibly.
  An attempted division of a maximal vertex is tested by freezing the external
  labels and intersecting with their kernels. GroupClosure tracks positive
  refinements and index bounds.
* Finite random tests replace the Gaussian test in the draft. The same
  probe on every vertex is reused throughout the finite family. The isometry
  into the vertex space is characterized by its action on spanning source
  features. No inverse onto that space is assumed.
* Bad labels lose at least one bit of image size because the new image
  order divides the old one. For good labels the second moment follows by
  summing over offsets with the exact dimension factor on the subgroup.
  The representative is chosen before the offset and has maximum weight
  in its collision class.

The fresh replay now includes the full finite-group inverse argument,
the rank estimate and the potential inequality. It exited successfully.

## Multiplication matrices, 2026-12-13 03:41 UTC

The finite-group bound is now unconditional with an explicit image
parameter. It does not depend on the choice of unitary table. The maximum
in GroupSpec uses all matrix representations passing the unit character
norm test. It is attained because the sizes are natural numbers bounded
by the group order and some block of the sign must be active.

The large-norm descent adds the image budget B to the potential. This
keeps its ratio to the initial value bounded below by 1/(3r) throughout
the recursion, avoiding an extra logarithm of B. For small norm, choose a
kernel and translate maximizing absolute conditional bias M. Subtract
the signed endpoint M in each active block. The deviations have one sign,
giving 1 − |mean| ≤ L (M − |mean|). The argument includes zero bias,
rank one and the trivial group. Index logarithms add before rounding.
The integrated fresh replay exited 0.

## Nilpotent groups, 2026-12-13 03:49 UTC

The audit uses paper/nilpotent.tex with SHA-256
`c57962ab0a885ab17ab0eccf394b21a234f32aeebecb28a0ef65ec8f5d8cf4aa`.
For an active irreducible every linear relation among two-sided translates
of the sign transfers to its matrices. Testing an eigenvector shows that
its eigenvalue occurs as a supported frequency of some two-sided cyclic
slice. Testing only the cyclic restriction through the identity could
miss it. The slice matrix is a submatrix and its Fourier support is
bounded by the original real rank r, giving the order bound 2r².

The rest of the argument uses a line with orbit size at most the degree
m. Its stabilizer has index at most m. A chain of normalizer extensions
gives at most log₂ m further generators. Recording the action on words
of length less than c suffices by induction up the upper central series.
Each record position has at most m times the eigenvalue order bound
possible values. The class-zero case and m = 1 are included. No prime
restriction is needed. The growing-class assertion is eventual and
requires ranks tending to infinity. Fresh kernel replay exited 0.

## Coefficients and hidden locations, 2026-12-13 03:56 UTC

The ordinary polynomial-square inequality in fourier/coefficient-balance.md
is verified, including repeated variables, complex phases, constants and
the zero polynomial. The proof uses a finite monotone iteration on block
weights. If a step fails the balancing criterion it halves the normalizer.
A bound on the total weight and Cauchy–Schwarz rule out 32d² consecutive
failures. The fourth moment is a finite orthogonality calculation.

The noise estimate uses a positive discrete walk and averages a finite
selection of integer times. It handles singular reference laws. Conditioning
on a rare event never changes the law used to define the weak positions.
For the parent bound, iid fillers in every column preserve both product
marginals and equality of the two sums. The collision calculation takes
place before conditioning. The integrated fresh replay exited 0. This
checkpoint verifies ingredients of the stretched-exponential argument.

## Explicit addition bounds, 2026-12-13

The statement and normalization were checked against paper/abelian.tex,
including the version with SHA-256
`df02eb6dcbaf59fc7a95c663277ded560ad57b792d6c20e6d6f226ea0f45cb82`.
The threshold works for every real d ≥ 1 with D = 10⁹ ceil(d).
The assumptions are K ≥ 1, log K ≥ 10¹⁵ D³, support size at most K^d
and coset loss at most |T|/K for every generator set T of supported
differences. No assumption on the exponent or generated subgroup is used.
The conclusion scales by the square of the original coefficient norm.

Two places require care. First, the auxiliary character can separate
different labels contributing to the same monomial. A single predicted
label per monomial and Fourier inversion suffice for the lower bound.
Second, the individual posterior probabilities need not factor. After
paying their joint error, the formal proof uses a single good monomial
for each sum, with arbitrary choice when none is good. The bound
charges exceptions twice. No division by a zero-mass sum is needed.

The optimized sign proof yields a numerical upper bound on the cost
of query answers in bits. This implies the query-count estimate after
removing trivial character queries. The protocol sends both shares.
For finite outputs the indicator-polynomial reduction controls the
rank separately in each test, including constant zero output. The
explicit form is in LogRank/Stretched/RangeSpec.lean. The proof of
the original subpower results remains available independently.
Fresh kernel replay of all 314 local modules and their imports exited 0.

## Tensor cancellation ingredients, 2026-12-13

A cancellation step needs care where characters vanish. Equality of
products of characters does not in general permit division. For the
decoding step, equality after restricting the noise is enough only in
conjunction with irreducibility of the product on that subgroup. The
lemma Interaction.Tensor.global_cancel obtains a local intertwiner
of the form M ⊗ I. The product intertwiner space there is a line
containing a nonzero global intertwiner, so M ⊗ I is itself global.
Cancelling the invertible tensor factor now gives a global noise
intertwiner. This argument uses no pointwise division of characters.

The elementary order and subgroup refinement lemmas in this checkpoint
assume solvability. The transport, averaging and matching lemmas
separate these group-theoretic inputs from the entropy argument.
Fresh kernel replay of the 383-module graph exited 0.

## Single fixed-factor test in finite solvable groups, 2026-12-13

Compared against paper/finite.tex, SHA-256
`194dbc0499868b34b56874ff10e6e514ad284410a9b9f6e36961921c92483eda`.
The solvable case needs only one simultaneous subgroup test. The
quantifiers over the noise representations follow the choice of the
subgroup. The matrix factorizations are equalities of intertwiners,
including for nonfaithful representations. No external group
classification result is assumed.

On a normal abelian section, ordinary irreducible types of the inverse
image replace the projective labels. Twisting by the section's linear
characters acts on the types. Picking a representative in each orbit
and randomizing over the twists taking a type to that representative
gives exactly the two marginals used in the matching argument. The
stabilizer of a type has order at most its squared degree. The descent
uses partial character sums for a common restricted orbit and the
inertia group of a label. See LogRank/Interaction/README.md.

Reducible restrictions and identifications of distinct restrictions
both pay for the decrease in the degree potential. The loss estimate
requires subnormality. For a general subgroup of a solvable group a
subnormal refinement is obtained first, preserving the violation and
paying an explicit quadratic cost in the original log index. The
low-norm branch uses a vector orbit bound and costs at most
274 C (1 + log(r+1))⁵ bits of index when the coefficient norm is at
most C. The 410-module fresh replay exited 0.

## Finite character monoid and decoding, 2026-12-13

The countable tensor monoid in the draft can be replaced exactly on
irreducible words by a finite monoid with one absorbing state. All
equalities in that state are treated as failures. The proof accounts
for them even when comparing two different representations. A
single entropy minimum replaces the greedy search for a subgroup.
An elementary gain inequality on two disjoint fibers suffices for
both separation and deterministic decoding. See the
[monoid guide](LogRank/CharacterMonoid/README.md). The heat argument
uses lazy finite draws, a variational entropy bound and orthogonal
single-coordinate projections. It assumes no Poisson approximation
or infinite sums. See [MonoidHeat](LogRank/MonoidHeat/README.md).

The first integration of the finite key type passed the theorem
axiom checks but failed the stronger all-declarations check. Lean
had generated an unsafe runtime implementation of the constructor
index of a two-constructor datatype. This was not a dependency of
any theorem. The datatype was replaced by a wrapper around Option
with safe elimination. The unchanged audit accepted every local
declaration and fresh replay of the 453-module graph exited 0.

## Solvable multiplication matrices, 2026-12-13

Audited the finite-group draft with SHA-256
`194dbc0499868b34b56874ff10e6e514ad284410a9b9f6e36961921c92483eda`.
The solvable specialization is complete, including nilpotent groups of
unbounded class. The proof substitutes finite shared random signs for
Gaussian tests, and a real linear functional for a resampling comparison
of absolute norms. [SolvableSquare](LogRank/SolvableSquare/README.md)
records where each error enters. No classification theorem or result
about arbitrary nonabelian simple factors is assumed.

The integrated build and all-declaration audit passed. Fresh replay
exited 0 for the entire 500-module graph at 04:55 UTC. The proposed
2/3 improvement in the new marked-records note is outside this
checkpoint. The 3/4 exponent and the solvability hypothesis are
explicit in [SolvableSpec](LogRank/SolvableSpec.lean).

## Partial matrices and entropy balancing, 2026-12-13

The fractional-cover calculation works directly on a row basis and
chooses a separate auxiliary sample length from the column inclusion
probability. This removes the additional log(2/δ) factor in the
fractional-cover draft. The proof explicitly assumes δ ≤ 1, which
is automatic for nonempty matrices. It handles the empty cases too.
[Fractional](LogRank/Fractional/README.md) contains the details.

In the integer box argument two successive rank plateaus yield
invertible commuting shifts. The resulting quotient preserves rank
on the specified interior with only 2r+1 positions removed at each
end. The sum of the side lengths still has a quadratic lower bound.
The protocol proof treats boundary strips by exchanging endpoint
messages. See [Flat](LogRank/Flat/README.md).

[Balance](LogRank/Balance/README.md) and
[BalanceWalk](LogRank/BalanceWalk/README.md) give a discrete proof of
the change of measure in the heat-balancing notes. It uses no assumption
of cancellation in the monoid. The loss of information when shifting
is paid explicitly by the decoder estimate. This 550-module verification
is a proof of the balancing and list estimates, with no assertion yet
about the final 2/3 rate. The full fresh replay exited 0 at 05:10 UTC.

## Two thirds for solvable groups, 2026-12-13

The marked-record proof was checked against the following versions.

| Read-only source | SHA-256 |
| --- | --- |
| fourier/heat-balance.md | `7a8f9f01b6e0a19bb831ad389c04836fe221f53b214e7d6f69cc0029e4110958` |
| fourier/heat-monoid.md | `8c789c964bf914d2b8bc66812574db16b07765260a8e4b420c83920a3c0cd456` |
| fourier/marked-records.md | `0135ceaefab5e9c346c5463086c7793ffb83bf2290c540f12108965f53695400` |

The key risk is conditioning on an adaptively chosen marked set. Treating
the remaining inputs as independent without paying for this conditioning
would leave a gap. [LocalRecord](LogRank/LocalRecord/README.md) compares
two precisely specified experiments, then selects a representative of
each record. A single representative works simultaneously for all sign
probes and all group elements. The proof does not need modal choices
for continuous families of matrices.

[BalanceBook](LogRank/BalanceBook/README.md) controls cancellation under
the new weights by a separate error estimate for each list. A density
bound alone controls the cost of exclusions but cannot preserve phase
cancellation. The full [proof](LogRank/TwoThirds/README.md) works for
all finite solvable groups. It requires no classification theorem.
The 616-module graph passed fresh replay at 2026-12-13 05:27 UTC.

## Quadratic threshold and character queries, 2026-12-13

The scalar result for arbitrary complex coefficients requires care about
its quantifiers. The estimate for marked experiments originally used
both a lower and an upper bound on log K. An upper bound is unnecessary
for the final statement. Widening the internal polynomial estimate
allows the cubic-threshold theorem to cover the entire remaining range.
[Array](LogRank/Array/README.md) gives the exact parameters, including
the change of scale needed to pay for the density bound.

The abelian specialization charges the answer length of an ambient
character after extension from a subgroup. Merely bounding the order
of the restricted character would be insufficient. See
[AbelianKernel](LogRank/TwoThirds/AbelianKernel.lean).
The resulting parity and exact character-tree bounds were checked
alongside the scalar result. Fresh replay passed at 2026-12-13 05:37 UTC.

The new general-group manuscript `paper/balanced.tex` at
`bab61ee2a7954f93f0e3fbcfd0648ca12048154cbb90f1f839d5791a29a42c80`
includes additional structural input and a parametrization of alternating
factors. The 2/3 theorem in this checkpoint concerns finite solvable
groups. The general-group bound with a separate image parameter remains
unconditional. No classification-dependent generalization has been
silently folded into either result.

## 2026-12-13 05:46 UTC — popular products and tensor powers

* Reviewed the sparse-products note at SHA-256 `a4b310b58552cbd005cde9dba0a29b8b906c6569256ab4306a9bbad02eacb00d`. The multiplicity condition ranges over realized products. The protocol uses real rank on the restricted inputs, and the density is measured against the larger of the two input sizes. The completion argument works in arbitrary finite groups. The final order-free protocol here uses solvability.
* Checked the first part of the tensor-powers draft at SHA-256 `60808f535a6d65684327fd2ba197c18430d38a8b06f76d157ae3d67e9820b304`. The regularization proof retains every dimension, using a positive shift in the determinant. The quantum entropy inequalities use finite real matrices and include zero eigenvalues. Projection to support, pinching and the entropy loss under splitting are proved internally. The short estimate concerns a minimum of the loss and a cutoff. It alone gives no upper bound on loss once the cutoff is exceeded.

## 2026-12-13 05:58 UTC — full tensor rank reduction

* The logarithmic scale U need only satisfy 1000 ≤ U ≤ log R and log m ≤ U/128. The additional lower bound on K = exp U in terms of log R in the draft is unnecessary for this proof. Above 128 m d log(2m), with d = log R/U, the short test gives the full loss bound. Below that threshold, the number of spectral buckets is small enough to pay its log cost at each step.
* The entropy argument uses a finite Bessel inequality to compare the compressed state with the original state. The lowest bucket allows arbitrary small and zero eigenvalues. A two-stage measurement discards the label of the first bucket before applying the divergence estimate. See the PowersBlocks proof guide.
* The arbitrary-matrix communication result under a power saving quantifies over every submatrix above the rank threshold. The cheaper tensor direction can depend on the submatrix. This result uses no external communication-complexity hypothesis.
* The two implications for the original tensor span pass a hypothesis of type `Powers.CubeRoot` explicitly. At this checkpoint its proof was still under development. The kernel's axiom check on these implications does not by itself prove their premise.

## 2026-12-13 07:18 UTC — simple sections and analytic inputs

* Rechecked `paper/balanced.tex` at SHA-256 `d177c3be0f40f6744dfd03ffdda8c1c4e54ee94a877e4a155aa74e97b5ee211d`. For the structural steps we use an explicit assumption that every nonabelian simple quotient of every subgroup has log order at most B. This property passes to subgroups, quotients and extensions. The proof of subnormal refinement gives log index at most u(1 + 32 B² u) when B ≥ 1 and u is the original log index. This version uses elementary group theory throughout. It leaves open the draft's removal of a simple-section parameter.
* The proof of [intertwiner transfer](LogRank/ComponentTest/README.md) works with ordinary unitary representations and kernels of arbitrary epimorphisms. The restriction to each centralizer preimage must have scalar commutant. Merely assuming irreducibility on the whole group would not supply the spanning step.
* The independent analytic proofs of [regularization](LogRank/SongRegular/README.md), the [mixed estimate](LogRank/SongMixed/README.md) and [one potential step](LogRank/SongOverlap/README.md) address parts of the [Song and Zhang argument](https://hexagonmath.org/pdf/2612.01226v1). The cube-root rectangle bound itself remains a premise at this checkpoint.
* An interrupted run had no receipt. A complete new build, declaration audit and fresh kernel replay subsequently passed.

## 2026-12-13 07:33 UTC — multiplication with bounded nonabelian simple sections

* The structural parameter is inherited after restriction. At each scale K we need log order at most K⁷ for nonabelian simple sections. This includes solvable groups with no extra numerical cost. The index bound for the ordinary test fits the character-monoid argument at this smaller threshold. A violated inverse test may be refined to a subnormal subgroup later.
* With real rank r and B ≥ 1 bounding the log orders, taking K to be the larger of B^(1/7) and the original rank scale proves a uniform bound of max(B²¹⁸, exp(10¹⁷ log(2r)^(2/3))). This covers any number of factors. The statements in [SectionSpec](LogRank/SectionSpec.lean) concern both the bit protocol and the log₂ index of one monochromatic left coset. In particular there is no fixed bound on the length of a solvable series.
* The exact subgroup test quantifies over noise representations that stay irreducible on the test subgroup and whose cubed degree is at most exp(t). The fundamental [transfer argument](LogRank/ComponentTest/README.md) avoids assumptions that extensions of projective representations split.
* The analytic bridge handles rank zero by a constant protocol, including empty input sets. At this checkpoint the local-to-global rectangle argument was still external to the audited graph.

## 2026-12-13 07:50 UTC — cube-root and tensor-power communication theorems

* Rechecked the revised tensor-power draft at SHA-256 `9c5a08fc77de7f22fdd6283a54f6b7b0f01cbec79db5d93ed8328bd68f216be1`. Its hereditary theorem includes all positive ranks. The arbitrary-encoding versions now cover rank one via the direct protocol. The theorem about the original tensor span still has the stated hypotheses r ≥ 2 and m ≥ 1.
* The external input identified earlier has been proved internally. [SongZhang](LogRank/SongZhang.lean) establishes the cube-root estimate of [Song and Zhang](https://hexagonmath.org/pdf/2612.01226v1) by combining the verified rectangle theorem, regularization and terminal protocol. The proof includes zero probabilities, singular input data, and arbitrary injective real encodings. An encoded matrix with rank zero is identically zero. A constant leaf suffices, with correctness vacuous on an empty domain.
* The conclusion about the full matrix does not assume any saving for its submatrices. The [encoding proof](LogRank/PowersEncoding/README.md) pays a factor at most two for the tensor rank in any degree, using two row classes instead of expanding an affine power. The threshold and density in the hereditary result retain the required quantifier order.
* No general logarithmic or subpower bound for arbitrary matrices follows. The allowed dimension bₘ of the tensor span may be as large as order rᵐ for fixed m.

## 2026-12-13 07:50 UTC — finite-group parametrization

* The parameter-free transfer remains conditional on [PolynomialCharts](LogRank/ChartSpec.lean). The pullback matrix is the full multiplication matrix on the direct product of two parameter groups. Choosing preimages locally requires no group law for the parametrizing maps. Counting only the rank of the submatrix on private inputs would give no such estimate.
* A separate [coset proof](LogRank/AltIndex/README.md) replaces the primitive permutation estimate in the small-index lemma of the balanced draft. The assumptions on m and log e are explicit. An [ordinary representation](LogRank/AltTuple/README.md) of dimension d has a nonzero vector fixed away from a number of points p with p log m ≤ 40 log d in the stated range.
* The projective lifting lemma in this checkpoint starts with a finite covering group whose kernel acts by scalars. The proof patches small-support lifts and counts obstructed disjoint ten-point subgroups. The [permutation construction](LogRank/PermutationNetwork/README.md) uses fixed disjoint sets with sizes between five and eight. They suffice for the perfect-group argument. The draft's moving five-point slots are unnecessary for this version.

## 2026-12-13 08:11 UTC — alternating and small composition factors

* The unrestricted finite-group deduction in the balanced draft uses a size bound for nonabelian simple groups, labeled `eq:simple`. The version checked here uses a weaker polylogarithmic estimate for faithful unitary actions. [SimpleOrderSpec](LogRank/SimpleOrderSpec.lean) states both inputs without any assumptions of proof. [Layers](LogRank/Layers.lean) establishes both implications. The unrestricted conclusion remains conditional. No classification axiom, automorphism classification axiom or analytic estimate for representations of simple groups is imported as an assumption on the unconditional results.
* A group with only alternating nonabelian composition factors can have large nonalternating simple sections. For instance, every finite group embeds in an alternating group by duplicating its regular permutation action. Applying a composition-factor condition to an arbitrary subgroup would therefore leave a gap. The [low-index restriction](LogRank/RelativeNormalizer/Index.lean) controls the stabilizers actually needed. Its threshold can be fixed throughout the induction.
* A second distinction concerns central covers. The perfect preimage of the unmarked group need not split over the kernel. The [graph construction](LogRank/AltSlots/README.md) uses determinant restrictions to keep the group finite. Its scalar kernel preserves the composition profile. Projective descent then gives an ordinary representation on the multiplicity space.
* Directly multiplying bounds for all entries of each layer could pay repeatedly for the lower degree and lose polynomial control. [The restriction argument](LogRank/Layers/README.md) charges each rectangular embedding by a power of the ratio of the degrees. Completeness and the sum of multiplicities times degrees justify the fixed exponent, including for reducible representations at the last step.
* The resulting unconditional protocol uses the rank of the full multiplication matrix. The auxiliary bound B applies only to simple nonabelian composition factors other than the alternating groups, and need not bound the group's order. The explicit cost is the maximum of B^5668 and exp(10²³ log(2r)^(2/3)). The proposition for the purely alternating case includes all finite solvable groups by vacuity. The existing solvable theorem gives a smaller constant.

## 2026-12-13 08:27 UTC — rank-dependent tests and explicit simple-factor models

* Rechecked the finite-group draft at SHA-256 `d177c3be0f40f6744dfd03ffdda8c1c4e54ee94a877e4a155aa74e97b5ee211d`. Its simple-group estimate cites classification and minimum complex degree bounds. This is an external input to the draft. No such theorem is assumed as an axiom here. The [new reduction](LogRank/DegreeSpec.lean) only needs a polylogarithmic log-order bound for faithful representations of dimension at most the square of the full rank, on the nonalternating nonabelian composition factors of the given group. The subnormal requirement is preserved when descending to the faithful image and the kernel of a block action.
* We verified the [matrix models](LogRank/StructuralSpec.lean) directly. For example one transvection surviving an SL map suffices in [the separation proof](LogRank/Separation/Linear.lean). No surjectivity onto the ambient factor is needed for this step. A bound on ambient order remains essential. For Suzuki and small Ree the definitions specify generators and a field size. These proofs certify the models and stated central quotients without asserting that every other model is isomorphic. For a claim about composition factors there is no requirement to infer simplicity merely from a presentation.
* [The difference-set proof](LogRank/Difference/Count.lean) tests membership in conjugacy classes using a character. Faithfulness is used to keep the diagonal value off the exceptional list. The estimate allows collisions among character values of different classes. The empty-set cases of the cardinal bound do not justify taking logarithms, so the log version explicitly requires two nonempty sets.
* [Coset reductions](LogRank/CosetCharts/Spec.lean) require the index test for each relevant nontrivial irreducible, and the restriction ratio test for **every** irreducible constituent in each tower step. The product proof sums over isotypic components, so there is no cost proportional to the number of factors. The rank in all resulting communication bounds refers to the original full multiplication table.
* The universal statements `SimpleStructure`, `SimpleSeparation` and `SimpleDifferenceBound` are sufficient hypotheses. No universal coverage claim follows just from the list of verified examples. The reduction to `SimpleOrderBound` also remains available.

## 2026-12-13 08:38 UTC — finite output alphabets and concrete linear groups

* For a rank-r matrix with at most b distinct entries in each row, [the interpolation theorem](LogRank/Alphabet/Recode.lean) gives rank at most choose(r+b−1,b−1) after arbitrary row-wise recoding over the same field. Commutativity of pointwise products allows multisets in place of ordered tuples. Real sign matrices made from complex data use a separate rectangular complexification proof. Empty domains and zero rank are included.
* The character, parity and communication conclusions use a common output code across all inputs. They need only ⌈log₂ b⌉ binary tests. Communicating an output symbol has not been assigned unit cost. In the [ordered product version](LogRank/Alphabet/Cover.lean), a party sends its choice of cover once before the separate bit protocols. The constant-output and rank-zero cases cause no division by zero.
* The [linear group protocol](LogRank/ActualLinear/Spec.lean) has no structural premise for GL, SL, PGL or PSL. The perfectness and projective simplicity arguments use a third coordinate in dimension at least three or the field-size condition in dimension two. The remaining small groups enter by their orders. The proof does not impose a lower bound on the dimension of the input group.
* The quadratic form proof includes characteristic two and uses its explicit nonsingularity condition. For [the six exceptional models](LogRank/SimpleDegree/Exceptional/README.md), the hypotheses refer to concrete actions preserving specified forms. The central image arguments prove three simultaneous certificates. A claim identifying all other presentations of the simple groups with these models would require additional proofs.
* The [suborbit test](LogRank/CosetCharts/OrbitalSpec.lean) needs a faithful primitive action and a nontrivial suborbit satisfying one of two bounds. The ambient index contributes to the protocol. No existence claim for such actions on all simple groups has been added.
* Solution printed 453 checks. Of these, 451 had exactly the three standard axioms. The two bit-composition lemmas `Alphabet.protocol_bits` and `Alphabet.parity_bits` used only `propext` and `Quot.sound`.

## 2026-12-13 09:04 UTC — ordered sums and explicit simple-group alternatives

* The read-only source `lower/ordered-sums.md` had SHA-256 `a8dc5bac77129c3479fdf123fe2a932056e5e9b54f9534a366a279c6656380d6`. The [path definitions](LogRank/OrderedSpec.lean) impose the height bound on **every** partial sum, including the starting point. The private-output protocol lets Bob use his column in a leaf. Announcing a Boolean output costs one more bit. A rank-one factor with arbitrary real row values need not be a cheap step, so the protocol assumption is explicit.
* The [rectangle conversion](LogRank/BobRank/Main.lean) uses hereditary column-constancy and rank. The proof controls the number of values remaining in a fixed column by restricting to one row per value. It needs no independent bound on the size of the output alphabet.
* [The improved recurrence](LogRank/Ordered/Refined.lean) retains k in the cost of reading the lower-order tuple. With d = ⌈log₂(2+m)⌉ + c it gives (8192 d²)^(k−1) (k−1)! d. The first version is also retained, since the factorial can dominate when k is large. The [integral rectangle example](LogRank/Ordered/Applications.lean) permits arbitrary integer weights. Each step needs just one bit for Bob.
* The [algebraic argument](LogRank/OrderedAlgebraic/IntrinsicSpec.lean) allows equations depending on both inputs. Translation ambiguity must be excluded within the specified span. A condition on just the first coordinate along lines is much weaker. For `lower/switching-cylinders.md` at SHA-256 `22cb91860db268fc32ac6da53c3ba2a1f471edcb937f3b4ca0640395078d10dc`, [the equivalences](LogRank/Switching/Main.lean) include a fixed schedule, smooth polynomial graphs, ordinary 0,1 rank and the ±1 convention. The [bounded-height reformulation](LogRank/Ordered/Equivalence.lean) also leaves unrestricted log-rank open. The additional note about the span dimension of the steps is outside this checkpoint.
* [The symplectic protocol](LogRank/ActualSymplectic/Spec.lean) includes the small-parameter cases. The [concrete classification reduction](LogRank/SimpleDegree/Exceptional/FactorSpec.lean) covers central images of the specified exceptional models with their actual field conditions. A central image requires a surjective homomorphism with central kernel. Universal coverage by these alternatives is explicitly a premise. No classification theorem has been postulated.
* The first audit attempt rejected the output for `BobProtocol.announce` because it needs **no** axioms. The parser now recognizes that exact Lean message and still rejects any missing requested name. A generated unsafe constructor-tag implementation was also caught. Replacing the three-element index by `Option Bool` removed it without changing the unsafe-declaration check. Of the 589 printed results, 585 use all three standard axioms, three use only `propext` and `Quot.sound`, and one is axiom-free.

## 2026-12-13 09:21 UTC — span dimension, public traces and Boolean polynomial tests

* The read-only note `lower/dimension-ordered-sums.md` had SHA-256 `8023be3518bb6cad3e1bb7779afc763ec606b1974802b27d7591b873fbb0ec5b`. The [checked statements](LogRank/SpanWalkSpec.lean) allow arbitrary vector increments. The quantity q is the real dimension of the span of the step functions on the whole input product. A separate theorem allows each scalar projection to have its own space of dimension ≤ q. These conditions cannot be inferred from low rank of the final matrix.
* The [proof](LogRank/SpanWalk/README.md) orders the successful tuples by radius from a prescribed time, breaking ties uniformly over inputs. The first nonzero rows are linearly independent. Selecting those rows preserves the earliest success in each column. Rank is used twice, once on the test-versus-input-pair matrix and separately on the two-party matrices for fixed tests.
* The [search](LogRank/SpanWalk/Search.lean) excludes every earlier test throughout the retained rectangle. It guarantees only a positive mass for the selected test there. Taking a successful leaf to make the recorded heights constant requires a separate protocol and explicit payment. This distinction prevents an invalid inference from nonzero density to a monochromatic rectangle. The intermediate density estimate tracks both area and conditional success.
* Using two successive endpoint choices gives degree k+1 instead of 2k−1 at fixed k ≥ 2. At k = 2 the proof uses cheap steps, and at k = 0 or 1 the protocol can return a constant displacement. [Boolean walks](LogRank/SpanWalk/WalkSpec.lean) include every time and allow signed moves. Their equivalence to the general conjecture does not establish the existence of such walks at a given width.
* For the elimination principle in `lower/private-walks.md` at SHA-256 `79678cd737b03de36892301b3d86c622400e8f14f4379cb02ba16933d1b2a421`, [the protocol](LogRank/Trace/Eliminate.lean) uses row differences, allowing rank zero. Its witnesses all belong to a fixed low-dimensional space even as the row set changes. The private-walk application is separate.
* [The transversal obstruction](LogRank/Transversal/Spec.lean) assumes the top-degree terms in the chosen subcube are transversals and the coefficient signs come from a quadratic parity function. Arbitrary magnitudes are permitted. The source `lower/transversal-obstruction.md` had SHA-256 `fdd3f534dad0cf12064a3eb0e7405409a47266eb15a66bf8c4f671535c32339c`. [The sensitive-block obstruction](LogRank/MixedSampling/Spec.lean) handles adaptive weighted choices from §2 of `lower/mixed-and.md` at SHA-256 `aa5b64f50d98cb0324460c1798e809de65ffd4b1b548805283c3864676298f37`.
* Of 648 printed checks, 644 depend on exactly the three allowed axioms, three use only `propext` and `Quot.sound`, and `BobProtocol.announce` uses none.

## 2026-12-13 09:37 UTC — private walks, sparse AND and full inverse semigroup products

* The private-walk draft `lower/private-walks.md` had SHA-256 `79678cd737b03de36892301b3d86c622400e8f14f4379cb02ba16933d1b2a421`. The checked result improves the exponent 2k−2 to k for k > 2. It also permits vector weights. [Certificate](LogRank/PrivateWalk/Certificate.lean) uses a second witness on the rows passing the first. A trace fixing the first record lies entirely in that row set, so the second witness is still minimal on every such trace containing a joint success. The product of the two tests has nonempty support. This addresses both quantifiers in the trace condition. The proof pays for two successive trace choices inside one application of elimination.
* The [uniform version](LogRank/PrivateWalk/Uniform.lean) goes beyond a fixed finite input family. It compresses columns by the equivalence relations they induce on representative rows. Keeping only the number of outputs would be insufficient for local decoding. There is no requirement that different columns share coefficients or levels. The simultaneous step hypothesis in `PrivateSteps` includes the time index in Bob's input. Separate protocols indexed by a public time do not by themselves satisfy this hypothesis.
* Positive lists obtained from Boolean protocols have heights 0 and 1, but their dictionary can leave the original column space. The [equivalence](LogRank/PrivateWalk/Equivalence.lean) does not impose membership in that space. A general construction of small dictionaries remains open.
* The two AND drafts `lower/mixed-and.md` and `lower/private-and.md` had SHA-256 `aa5b64f50d98cb0324460c1798e809de65ffd4b1b548805283c3864676298f37` and `b9a505e00a0640302030d61da7c224f7cf6d1f65a0a04cf2eb2803909c28e52e`. The [mixed proof](LogRank/MixedAnd/README.md) fixes weights at the beginning of each batch so any failed probe gives the claimed progress. In the private version the bounded range applies to every subset of each allowed Alice input, including those subsets that are absent as original inputs. The hypothesis on the downward closure is essential to the argument.
* The inverse-semigroup draft `lower/inverse-semigroups.md` had SHA-256 `bc2f21264c692ceb562cc18417d891e834f4e95987d2f69add506aa5d547999c`. The [reduction](LogRank/InverseProduct/README.md) takes the real rank of the entire product table. The bare formulation derives the inverse identities from associativity and unique mutual inverses. The bound using direct squares tests the maximal group problems up to rank r³. The orbit variant needs rank r on the individual groups and a separate bound for conjugation orbits. The symmetric inverse monoid and its order-preserving subsemigroup have unconditional results. A general two-thirds bound via `inverse_of_classification` retains the open coverage hypothesis.
* A preliminary replay targeting a module prefix in the AND development hit signal 11. The single-module replays passed. The release check uses the complete import closure of Solution under one fresh replay. All 729 named axiom reports used subsets of the permitted three axioms, including one empty set.

## 2026-12-13 09:38 UTC — false two-sided readout cost in the binary pencil note

The read-only draft `lower/quadratic-pencils.md` (SHA-256 `a80972286b8ef3c0c0caf848ab692c94280eb8d11fd7abf7b0cb53c7f4f050d8`) says in “Recovering a vector of bilinear forms” that another m bits suffice for both parties to learn the list from two private shares. Sending a single share only lets its recipient reconstruct the list.

[Lower.lean](LogRank/BinaryPencil/Lower.lean) proves `BinaryPencil.readout_counterexample` for **every m ≥ 9**. Take the m matrices with nonzero entries in positions (0,i) and (i,0), over the binary field on m+1 coordinates. Every linear combination is a sum of two rank-one matrices. Setting both inputs' extra coordinate to one gives the coordinatewise vector difference. A monochromatic transcript rectangle in this restriction contains at most one input pair, since the vector difference is injective with either argument fixed. Thus a common-output protocol requires at least 2m bits. For s = 2 this strictly exceeds the proposed 4s+m.

[Recovery.lean](LogRank/BinaryPencil/Recovery.lean) repairs the readout by sending both shares. With the stronger compression proof the budgets are 2s for shares, 2s+m for Bob and 2s+2m for both parties. The quadratic-parameter asymptotic estimate survives. This correction is independent of the original addition and lifting results.

## 2026-12-13 09:54 UTC — multiplicative paths, moving thresholds and transversal tests

* The read-only `lower/character-paths.md` had SHA-256 `01030e052d2e91a2995280f605487a9d1a34bba8c9ba7abeb0d9a173901dfd32`. The [multiplicative proof](LogRank/MultiplicativeWalk/README.md) establishes the reduction with a real parameter δ, the adaptive version and both trace variants. The formal path uses a padded index sequence as allowed by R ≥ 1. An omitted set is a set of positions. Repetition of a generator does not merge positions. All states use one public space.
* The independent [iterated-trace proof](LogRank/IteratedTrace/README.md) embeds that adaptive hypothesis using two complementary traces. The new theorem allows k traces per move. Its dyadic schedule gives an extra 6khq⌈log₂(2+N)⌉ bits to reduce from dimension d to sign rank at most ⌊d/qʰ⌋ for q a power of two. The threshold for public deletions is held fixed throughout a round, and adjusts between stages. A column move just before the final deletion is included in the charge. Optimizing against the cube-root theorem gives O((d log²¹(2d) (h log(2+R))ʰ)^(1/(3+h))) for sign paths with R generators. The connected inner-product bound uses rank on the full connected extension. The general existence of small iterated trace descriptions is still open.
* The [transversal refinement](LogRank/TransversalEnergy/README.md) uses the parity of extension counts to bound the number of top monomials in a two-valued polynomial. Through degree seven no restrictions on the other top terms or coefficient signs are required. The source draft `lower/transversal-obstruction.md` had SHA-256 `fdd3f534dad0cf12064a3eb0e7405409a47266eb15a66bf8c4f671535c32339c`.
* The binary pencil counterexample and corrected protocols recorded above are included. The full build issued 810 named axiom reports. Of these, 802 used all three permitted axioms, seven used proper nonempty subsets and one used none.

## 2026-12-13 10:10 UTC — private degree, short moves and transversal congruences

* Read-only inputs `lower/private-degree.md` and `lower/mixed-input.md` had SHA-256 `d02ee8b458a03090af4b809dfc01861b6feaf8fdf052ffa60d974446d9dbddb8` and `42cee723298992a640eb2f823928e9a7935f2a1c557a004a013e25d01c1fe282`. The [protocol](LogRank/MixedAnd/PrivateDegree/README.md) uses 2b+1 rounds in place of the draft's 2b²+1. A wrong baseline prediction yields a sensitive block at the actual point. Later rounds avoid every already fixed coordinate, so a correct output follows by the mistake bound. The [direct product theorem](LogRank/MixedAnd/MixedInput/README.md) explicitly requires the full independent group coordinates and a surjective private coordinate map. Arbitrary restrictions can lower rank and do not justify the same support estimate.
* The [short-move criterion](LogRank/ShortMoves/README.md) formalizes `fourier/quantum-short-moves.md`, SHA-256 `ca8c8fa2050d403e1b766b700b8a073134b3632a2b16196914cb1165256b0982`. It uses a finite product construction for exponential weights. Mixed differences form a five-value matrix, and projecting three compatible entries from its protocol requires shared indices. The geometric assumptions are conditional, including tests on all ambient labels.
* [Residue obstructions](LogRank/TransversalParity/README.md) strengthen the transversal audit. After normalization to bits the full set of transversals cannot be exactly the odd top terms in any positive degree. Separate congruences modulo four and eight allow the equal-magnitude result through degree fifteen when other top terms vanish. The stronger unrestricted top-coefficient conclusion through degree seven remains separate.
* The full build issued 864 named axiom reports. Of these, 856 used all three permitted axioms, seven used proper nonempty subsets and one used none.

## 2026-12-13 10:20 UTC — perfect matchings, sign loci and disjoint gates

* [Perfect matching evaluation](LogRank/Matching/README.md) corresponds to the read-only `lower/matching-evaluation.md`, SHA-256 `42c6c4b87536b764c473938281a43d3a5a110b8b64cf9ef01e7117ffc633740e`. The draft uses three external matching theorems. The formal proof derives the precise perfect matching polytope description using Mathlib's Tutte theorem, tight odd cuts and a descent on strict inequalities. It proves the required colored cubic bound directly by dimension. The potential n + 2z + 42 ≤ 14r + 4 uses a count z of exceptional vertices. Counting the two new vertices separately in the contraction is essential.
* For an affine score in 0 through b, the one-sided proof raises its minimum by one with at most three extra edges. The two one-sided budgets sum to 3b, improving the draft's 6b. With r the linear span dimension, at most 40r⁵ + 2r + 1 edge predicates suffice. The resulting exact output costs 2904b²⌈log₂(2+d)⌉² bits including b = 0. In the Boolean corollary, inverse affine maps on the two hulls justify transferring vertices. A general projection does not supply this identification.
* The [sign-locus bound](LogRank/Tangent/README.md) corresponds to `lower/tangent-cardinality.md`, SHA-256 `7b2321882fb945aa72e01c1e00ada5df52e998d5e5e24fb88613c8bab3e1a017`. The fourth-moment assumption is explicit. The [isotropic specialization](LogRank/ShortMoves/Isotropic.lean) also needs short moves and the antichain condition.
* The [disjoint gate result](LogRank/MixedAnd/Gates/README.md) uses positive completions to improve the query estimate from (5w−2)d to (2w−1)d. The source `lower/disjoint-negative-gates.md` had SHA-256 `271edb5e119fa03a8117e841e9b7fbda2c41f8b6f1c3efb61ada832c90c4da9f`. [Transversal tests](LogRank/TransversalExtra/README.md) rule out common odd ratios at degree sixteen under the specified top support.
* The full build issued 985 named axiom reports. Of these, 977 used all three permitted axioms, seven used proper nonempty subsets and one used none.

## 2026-12-13 17:29 UTC — unrestricted matrices and stable factorization

* The read-only source `paper/scale.tex` had SHA-256 `d1f9fda2af18773606a666d2827c3e6cc763a9eb600e3a8aadfd33bee2fa3618`. The two sections used in the [general-matrix implication](LogRank/ScaleBridge/README.md) were `balance.tex` at `08fcf408ae05bb066b9ca7789ad8f7ae551d8fe455a76b371b3c672df6426983` and `model.tex` at `16a5ac17ce7c711ce6cf9b5a10a90f47252ff10d00cf0c54989ed646a805c3c4`. The manuscript is a claim under investigation.
* [The stable factorization](LogRank/ScaleBalance/Stable.lean) is unconditional. The positive-support restriction is essential for reconstruction and is carried through every change of law. The minimum is taken over closed faces and the first variation comes from tilting on the minimizing support. The two-residual proof of [Procrustes](LogRank/ScaleNuclear/Procrustes.lean) works for rectangular matrices. The [square-root comparison](LogRank/ScaleNuclear/Root.lean) improves the stated factor two to one.
* In the low-scale branch a fixed column and a basis suffice. The [dichotomy](LogRank/ScaleBalance/Rectangle.lean) obtains the stronger threshold b < 64L² on the other branch, with likelihood budget b. The model uses the **same** coefficient array before and after squaring on each side. Different auxiliary spaces are allowed across the two sides. The [conditional conclusion](LogRank/ScaleBridge/Main.lean) holds in the original encoding and yields the joint-law rectangle without assuming independent inputs. No flaw in the stable factorization or its use in the implication was identified.
* The model and graded square are explicit premises at this checkpoint. [Regularization](LogRank/ScaleTransfer/Regularization.lean), [fixed points](LogRank/Brouwer/Main.lean), [Wick matching](LogRank/ScaleAlgebra/Wick.lean) and the [reduction to homogeneous degree](LogRank/ScaleAlgebra/Reduction.lean) are supporting theorems. Neither unrestricted subpower nor a general polylogarithmic log-rank result follows from these alone.
* The full audit checked 20,933 local declarations across 1,649 modules. Of 1,027 named axiom reports, 1,019 used all three allowed axioms, seven used proper nonempty subsets and one used none. Fresh replay exited successfully.

## 2026-12-13 18:12 UTC — Pencils and a finite replacement for the Gaussian argument

I checked the scale draft's pencil estimates and the variance and test-selection
steps in its cut argument. Source fingerprints for the two sections are
`6d7075905264c72b21d17ab7bd2f04a369d79e9be89d6f948e6109256ca29eb9` and
`0502cfe9c95ab4dc98467e1d18bc7c2dd5e595ca4e91d65b2377f00071d1d9ec`,
respectively.

* `ScaleCuts.pencils` takes `ScaleTransfer.LinearTransfer` as a hypothesis.
  Its proof uses a finite grid and greedy removal for the cover. The product
  comparison decouples one position at a time, allowing repeated fields on
  the same label.
* The proof of `ScaleSigns.khintchine` replaces Gaussian integration by
  parts with a coordinate flip in the finite uniform sign space. The two
  matrices before and after the flip need not commute. The scalar power
  comparison is applied entrywise between two separate orthogonal frames.
  Both orders of the rectangular block squares are required.
* The resulting `block_variance` estimate has a weaker decay exponent
  than the Gaussian calculation in the draft. `ScaleSlice.variance_small`
  verifies the remaining quantitative margin. A single finite grid of
  violating inputs suffices, since the mean vector gives a direction
  exactly. The bound on excluded mass is under the original law.
* This checkpoint certifies the abstract slice gauge and the implication
  from linear transfer. It does not yet certify the complete extraction
  proposition or an unconditional unrestricted subpower theorem.
* Fresh kernel replay passed. The full graph has 1,718 modules and 21,929 local declarations. Of 1,049 named reports, 1,041 use the standard triple, seven use proper nonempty subsets, and one uses no axioms.

## 2026-12-13 18:24 UTC — The graded square and simultaneous subtraction

The scale manuscript sections checked here have SHA-256 digests
`d03cbee09b1358d79c7b902082c0ff416be26d156dbc9e44b0033b9ff58dd7aa`
for algebra and
`0502cfe9c95ab4dc98467e1d18bc7c2dd5e595ca4e91d65b2377f00071d1d9ec`
for cuts.

* The homogeneous bound has coefficient 2^(−40(a+b)²). Individual
  permutation contributions can be negative. The proof controls the
  trace defect for each cut using one simultaneous choice of weights,
  then sums the losses. The graded bound has coefficient 2^(−165n²)
  and allows distinct alphabets, n = 0 and zero coefficients.
* `ScaleBridge.square_bound` closes the algebraic hypothesis. The remaining
  hypothesis of `scale_of_joint_model` asks for a common coefficient
  array for both moments. The general subpower result remains conditional.
* For the subtraction argument the map at each position is constructed
  from the original map. Each gauge controls its own residual. This
  avoids any inference that different cuts of the approximant are small.
  The errors are 2κ per position for the common-input signal and 19κ
  per position in the mean absolute recovery estimate. The second
  estimate requires complement replacement, proved for a common law
  in `ScaleProduct.regular_products`. The choice of phase and full
  extraction bound are outside this checkpoint.
* During replay a parallel edit for a future module temporarily
  overwrote `ScaleModel/Split.lean`. A separate build exposed the cycle.
  The previous file was restored byte for byte from v16 and the new
  proof moved to `AtomSplit.lean` outside the graph. The compiled
  object was unchanged. The restored file has SHA-256
  `52db3ad12d61dab100379ec4eb5c7fc8d3dfba8423b0bea2a6b3a60e58105181`.
  Every v16 Lean source other than the extended Solution matched the
  archive. The pre-build and post-replay source digests agreed.
* Fresh kernel replay passed for 23,553 local declarations in 1,822
  modules. Of 1,078 named reports, 1,070 use the standard triple, seven
  use proper nonempty subsets and one uses no axioms.

## 2026-12-13 18:35 UTC — Extraction with an explicit near-linear loss

* The [product transfer](LogRank/ScaleTransfer/Spec.lean) fixes one
  real input. Its witnesses can depend on the label. A common phase
  allows passage from a pointwise lower bound to a large complex mean.
  Conditioning on one of four phase events suffices. Each event is
  defined existentially, so ties and multiple witnesses cause no loss.
* For p low and q high output factors, write d for the exact target and
  κ = d/(100(q+1)). The enlarged operator bound is Q = 2(q+1)(R/κ)^5.
  The transfer is applied at exponent ξ/1000 and threshold τ/2. With A
  the transfer constant and base = 1/10000, the proof allows
  C ≥ 10000(1+A/base). This accounts for the dependence of Q on d.
* `ScalePrice.exponent` selects a single natural exponent before any
  instance is supplied. Empty families, repeated fields and zero
  probability labels are covered. Positive discrepancy rules out an
  empty total output.
* The assumptions of `ScalePrice.estimates` are both transfer statements
  with the sign conditions on their constants. The unrestricted
  subpower bound remains conditional on the joint model.
* Build and fresh replay passed for 24,004 local declarations across
  1,857 modules. Of 1,093 named axiom reports, 1,085 use the standard
  triple, seven use proper nonempty subsets and one uses no axioms.

## 2026-12-13 19:18 UTC — Unconditional transfer and extraction

* `ScaleTransfer.transfer` quantifies over real input data and real
  observations. The complexification is in the product tests of the
  conclusion. This is exactly the version used by `ScaleCuts.all_estimates`.
  A fully complex-input transfer theorem would be a separate claim.
* [The proof route](LogRank/ScaleTransfer/README.md) packs a common
  finite sample before selecting the tests. The violating tuple is
  drawn from the actual support. Its admissibility is preserved, and
  both restrictions are charged. The independent experiment is
  compared to the joint law with likelihood costs on both marginals.
  The division step uses a finite polynomial identity.
* The ordinary Hilbert specialization fixes the opposite input order
  in its auxiliary experiment. Its final signal has no power loss
  in τ/R. Both statements have common constants.
* In the local [model argument](LogRank/ScaleModel/README.md) the
  bound a ≤ base/100 on the test-list rate does not in itself imply
  a ≤ finalRate = base/256. The comparison `ScaleNumbers.final_gain`
  accounts for a factor of three on the logarithm of the multiplier.
  The two-projection saving uses 2⌊(n+2)/2⌋ ≥ n+1, which matters for
  odd n. The overall schedule and joint model remain outstanding.
* A genuine lemma originally named `Allowance.admit` was renamed to
  `admit_term` to keep the source scanner unambiguous. The forbidden
  token rules were unchanged. An interrupted replay produced no
  receipt. The complete check was restarted from the build.
* A fresh replay passed for 26,275 local declarations in 1,986 modules.
  Of 1,124 named axiom reports, 1,116 use the standard triple, seven
  use proper nonempty subsets and one uses no axioms.

## 2026-12-13 19:41 UTC — Embedding, affine comparison and scalar choices

* Both Grams use exactly the same polynomial embedding. The proof of
  [square_gram](LogRank/ScaleFock/Main.lean) multiplies the two
  representatives in the symmetric algebra. The support truncation
  of the embedding is justified by the degree hypothesis.
* The [affine comparison](LogRank/ScaleAffine/Main.lean) needs a
  quantitative Stein identity and a base comparison. Its auxiliary
  slope families are asymmetric. This is necessary to distinguish
  the ordered mixed moments and to make the base–base block zero.
* The [one-step certificate](LogRank/ScaleStep/Main.lean) pays twice
  for the degree reduction. It uses the square of the slot bound
  in the raw exponent to cover a power of the full product.
* The first build cleared the named axiom checks. The all-declarations
  check rejected the generated runtime implementation of the constructor
  index of `Role`. The inductive types `Role` and `Tag` now disable that
  compiler feature locally and use explicit case-defined indices.
  No audit exceptions were added.
* The repeated build, declaration audit and fresh replay passed.
  There were 27,174 local declarations in 2,038 modules. Of 1,135 named
  axiom reports, 1,127 use the standard triple, seven use nonempty
  proper subsets and one uses no axioms.

## 2026-12-13 19:52 UTC — Unrestricted scale and subpower theorems

* [Complete](LogRank/ScaleBridge/Complete.lean) closes both general
  targets. The public implications taking a joint model as input are
  still useful intermediate theorems. Their input is now proved by the
  [schedule](LogRank/ScalePass/README.md) and [iteration](LogRank/ScaleIteration/README.md).
* The comparison must hold under the future law chosen downstream.
  [Stein](LogRank/ScaleAdvance/Stein.lean) uses the discrepancy estimate
  on the prepared support. The positive covariance is fixed before
  the future law, and reconstruction uses the stored covariance.
  Terminal pruning estimates discarded words before substituting
  first-bin means. Reversing these operations would need a different
  regularity bound.
* One coefficient matrix approximates both Grams under a single law.
  [The common-family version](LogRank/ScaleCommon/README.md) fixes one
  family before testing any two short words. It uses the coefficient
  pairing with monomial factorials. The general argument needs only
  these finite algebraic identities.
* [An independent formulation](LogRank/PaperAudit/README.md) tests
  the statement of the scale draft, including its choice of entries
  and labelled leaves. Both directions are proved before using the
  bound. In particular, protocol budgets agree with actual worst-case
  path lengths after pruning unreachable branches. The same constants
  work from the public formulation to literal zero–one matrices.
  The converse handles a rank change of at most one by elementary
  inequalities, without assuming the scalar rate is monotone.
* [Joint mass](LogRank/ScaleBridge/Heavy.lean) comes from following the
  heavier child under the given distribution. Every entry in the
  resulting rectangle has the same value, including entries of zero mass.
  Empty products admit no joint law of mass one. Rank zero costs zero
  bits, as the power bound requires.
* The unrestricted theorem yields a rank-only subpower bound for
  [all product matrices](LogRank/ScaleBridge/Groups.lean). It does
  not establish the stronger 2/3 exponent for arbitrary finite groups.
  The [lower comparison](LogRank/PaperAudit/Limit.lean) concerns the
  displayed scalar rate alone. It gives no communication
  lower bound and leaves the polylogarithmic question open.
* The integrated build, full declaration audit and fresh kernel replay
  passed for 29,264 local declarations in 2,182 modules. Of 1,195 named
  axiom reports, 1,187 use the standard triple, seven use nonempty
  proper subsets and one uses no axioms.

## 2026-12-13 20:06 UTC — Independent query semantics and Gaussian interpretation

* The original three challenges and their [literal formulations](LogRank/QueryAudit/Statements.lean)
  imply one another. The proof uses real signs, the actual subset
  Walsh transform, exact finite answer sets and minima over trees
  measured on inputs. Existence of the minima uses Fourier inversion
  and the full support, independently of all three bounds.
* The budget index can be slack. [Pruning](LogRank/QueryAudit/Tree.lean)
  preserves all reached answers. Induction is on the tree so a zero-price
  query is harmless. The bit charge uses the full character image on
  the group, even at a node reached on a smaller input set.
* [The Walsh check](LogRank/QueryAudit/Walsh.lean) proves a bijection
  between masks and characters and equality with the complex cast
  of the normalized real coefficient. On binary cubes, minimum parity
  depth and minimum weighted character cost agree exactly.
* The Gaussian law uses independent mean-zero real and imaginary parts,
  each of variance one half. The [matrix integral](LogRank/ScaleGaussian/Words.lean)
  includes every entry, with conjugation on the second word. The integral
  is the complex cast of a real matrix. Its nuclear norm comparison with
  the observed moment is thus an estimate for the full expectation.
  [Rate](LogRank/ScaleGaussian/Rate.lean) connects the dimension exponent
  to the same constant used by the transfer theorem.
* This release does not include the newer proposed tangent bound.
  The integrated build, declaration audit and fresh replay passed for
  29,512 local declarations across 2,204 modules. Of 1,239 named axiom
  reports, 1,231 use the standard triple, seven use nonempty proper
  subsets and one uses no axioms.

## 2026-12-13 20:21 UTC — Effect estimates at all accuracies

* [Comparison](LogRank/TangentStates/Comparison.lean) uses the upper
  tail 2 exp(−k t²) for effects on the first real unit signal. With
  dimensions bounded by k^D and k^(Dm), log k ≥ A = (10⁶(D+1))⁶
  suffices. [Input.of_scalar](LogRank/TangentStates/Scalar.lean)
  gives these hypotheses directly from scalar concentration.
* The proof selects the joint event of success and small reference
  expectation for the fixed program. Normalizing the response on
  that event avoids a separate truncation of the program. The
  [clipping step](LogRank/TangentStates/Clip.lean) keeps singular
  inputs and permits a loss 2/L after adding a positive scalar matrix.
* [The mixed spectral law](LogRank/TangentStates/Ratio.lean) has
  positive eigenvalues on both sides at every pair of positive mass.
  Logarithms and negative powers are only interpreted probabilistically
  there. The log norm and trace moment use the actual matrices,
  including their kernels.
* [A reverse comparison](LogRank/TangentStates/Effect.lean) gives a
  strengthening of the draft's unit-signal corollary. The dimension
  threshold is independent of the requested accuracy δ and the
  auxiliary exponent m. The conclusion holds down to every δ > 0
  with δ ≤ 1. The proof here covers the real unit-signal case.
* This is one component of the proposed tangent bound. Its full
  communication conclusion remains outside this checkpoint.
  The integrated graph has 29,858 declarations across 2,245 modules.
  Of 1,279 axiom reports, 1,271 use the standard triple, seven use
  nonempty proper subsets and one uses no axioms.

## 2026-12-13 20:36 UTC — Relative variation, change of law and a bounded metric

* [The square estimate](LogRank/TangentAlgebra/README.md) uses the
  same comparison constant at every requested precision. The
  [projection argument](LogRank/TangentBalance/README.md) keeps the
  original scale of the covariance and proves the necessary lower
  bound even after a bounded change on the second side.
* [The metric](LogRank/TangentSeed/README.md) takes a different
  regularization of the Gram matrix. Adding Θ/256 and a positive
  scalar identity gives p ∈ [L,2L], an operator norm bound of eight
  and exact transport. Singular physical covariances are allowed.
  The final-law gain needs only the physical covariance error and
  the pointwise pairing, size and approximation estimates on its
  support. A vertical stack inequality accumulates gains with a
  coefficient of exactly one before the old squared trace norm.
* [Entropy continuity](LogRank/TangentShift/Log.lean) uses a
  truncated logarithm and costs at most 1+t log d at trace norm
  distance t. [Recentring](LogRank/TangentShift/Recenter.lean)
  explicitly changes the mean of the scalar test.
* The new rectangle implication requires `Exclude`. No unconditional
  tangent communication bound follows from this checkpoint. The
  integrated graph has 30,455 declarations across 2,302 modules.
  Of 1,344 axiom reports, 1,336 use the standard triple, seven use
  nonempty proper subsets and one uses no axioms.

## 2026-12-13 20:49 UTC — One coefficient step and the numerical schedule

* The multiplicity coordinates have [orthonormal columns](LogRank/TangentFock/Basis.lean).
  [The product](LogRank/TangentFock/Product.lean) intertwines the
  graded word multiplication, including the factorial ratio. This
  verifies its normalization independently of the probability model.
* [Multiplication by a fresh variable](LogRank/TangentFock/Axes.lean)
  discards the top degree. The Gram identity and the projected square
  expansion require a zero top degree of the field being appended.
  [The energy estimate](LogRank/TangentFock/Main.lean) uses orthogonality
  to the old sector and a two-term inequality for the new terms.
  No dimension bound on the full monomial space enters the operator norm.
* The [schedule](LogRank/TangentBudget/README.md) is selected before
  the marks, degrees and trial precisions. The likelihood cost includes
  the restriction to a [simultaneous event](LogRank/TangentBudget/Markov.lean).
* [The communication reduction](LogRank/TangentBridge/Main.lean)
  assumes a threshold exponent N for the rectangle statement. It gives
  c = 1/(N+2) and C = 500·11^N uniformly, including small ranks.
  The assumption is not discharged by this checkpoint.
* The integrated graph has 31,427 declarations across 2,355 modules.
  Of 1,398 axiom reports, 1,390 use the standard triple, seven use
  nonempty proper subsets and one uses no axioms.

## 2026-12-13 21:04 UTC — Common tangent and compressed update

* [The common operator](LogRank/TangentQuantum/Main.lean) satisfies
  all eight estimates for the same choice of spectral bands. It includes
  the dual commutation bound and is uniform over the allowed fields.
  The hypotheses are explicit in [Spec](LogRank/TangentQuantum/Spec.lean).
* The first trial interface I wrote retained only a bound on the
  unmodified test derivative. That was insufficient for the loss under
  clipping. [The revised interface](LogRank/TangentPoint/Spec.lean)
  retains relative growth for every contraction on the test space.
  [The proof](LogRank/TangentPoint/Main.lean) derives it by composing
  the decoding matrix with the contraction. This repairs the
  formalization without adding a hypothesis to the operator theorem.
* [The width argument](LogRank/TangentSpan/README.md) works at every
  prefix, even when a normalization factor is zero. The top grade has
  dimension below one. The [compressed update](LogRank/TangentArray/README.md)
  explicitly projects back to the required grade and preserves the
  vanishing condition. One product estimate on the whole field suffices.
* The trial theorem uses a test and a payoff estimate that must still
  be supplied. This checkpoint does not assert the unconditional
  tangent communication bound. The integrated graph has 32,236
  declarations across 2,415 modules. Of 1,462 axiom reports, 1,454
  use the standard triple, seven use nonempty proper subsets and one
  uses no axioms.

## 2026-12-13 21:20 UTC — Reusable tests and block iteration

* The [payoff calculation](LogRank/TangentClip/README.md) has been
  checked with the factor two from half normalization. The discarded
  direction is transported through a rectangular map. Its relative
  growth follows from a square contraction with the same Gram matrix.
* An average gain under one law need not survive further conditioning.
  In [the prefix invariant](LogRank/TangentRun/Prefix.lean) the lower
  bound holds under every admissible future law supported on the
  current set. This permits one final regularization before counting
  the gain. The projection witnessing recovery of the old rows changes
  with the alphabet. The test, metric and clip stay fixed for the block.
* [The full implication](LogRank/TangentRun/Main.lean) takes a single
  explicit premise. It is the [search theorem](LogRank/TangentCoarse/Spec.lean)
  for all initial fields and all later trial choices, with uniform
  constants. This checkpoint proves the implication only.
* Fresh replay covered 32,362 local declarations across 2,430 modules.
  Of 1,486 named axiom reports, 1,478 give the standard triple,
  seven use nonempty proper subsets and one uses none.

## 2026-12-13 21:31 UTC — Rate comparison and complex strip estimate

* [The literal equivalences](LogRank/TangentAudit/Equivalence.lean)
  cover any two distinct real entries and the smaller statement with
  only nonempty zero–one matrices. The rank for the former is the real
  rank of the supplied matrix. The rate [beats the scale bound](LogRank/TangentAudit/Main.lean)
  yet remains above all fixed powers of log rank. These are statements
  about the rate functions. The stronger communication theorem still
  needs the reusable test search at this checkpoint.
* The independent partial-transpose proof uses an explicit
  [quadratic penalty](LogRank/PPTStrip/README.md) on the complex strip.
  Taking the real parts of the two reflected points allows a symmetric
  comparison directly for complex coordinates. The proof uses a
  boundary derivative and avoids the singular Poisson weight.
* [The matrix identity](LogRank/PPTSquare/README.md) uses a single pair
  of positive definite matrices for all four powers. Both error arrays
  have total squared norm one on both edges. This requires using the
  trace-preserving map in opposite directions on the two edges and
  testing the opposite edge with the transpose of the partial transpose.
  The derivative is a difference of logarithmic costs. This is a
  different argument from the perturbation estimates in the first
  coupling draft.
* [Complex entropy lemmas](LogRank/PPTEntropy/README.md) allow singular
  states. The complex-power identities that need invertibility have
  explicit positive-definiteness hypotheses. This checkpoint proves
  the analytic comparison. The simultaneous coupling and its
  communication applications remain to be proved.
* Fresh replay covered 32,674 local declarations across 2,459 modules.
  Of 1,519 reports, 1,511 give the standard triple, seven use nonempty
  proper subsets and one uses no axioms.

## 2026-12-13 21:42 UTC — Test selection and simultaneous comparison

* [The test search](LogRank/TangentCoarse/README.md) fixes the field
  before the later laws and extra fields are supplied. The
  [optimizer](LogRank/TangentOptimize/README.md) prepares the maps
  before the tangent is chosen. Reversing either dependence would
  weaken the conclusion. [The combined reduction](LogRank/TangentRun/Arity.lean)
  uses a single set of arity constants for the two inverse statements.
* The [reflection argument](LogRank/PPTReflection/README.md) checks
  the case of four different positive definite states. The compatibility
  used is equality of the two products for every pair of outcomes.
  Equality of the averaged channels alone is insufficient for the
  proof. The derivative lower bound is −Δ/s − s/2 with natural logs.
* The [measurement estimate](LogRank/PPTMeasure/README.md) permits
  measured weights to be zero. The [common table](LogRank/PPTTable/README.md)
  is chosen for all certified losses at once. To apply it, the table
  on the boundary must be independent of the test, and the same
  parameter must be used for all terms in a sum of certificates.
* Fresh replay covered 34,902 local declarations across 2,601 modules.
  Of 1,549 reports, 1,541 give the standard triple, seven use nonempty
  proper subsets and one uses no axioms.

## 2026-12-13 21:57 UTC — Uniform recurrence costs and positivity limits

* [The recurrence](LogRank/TangentArity/Recurrence.lean) is deterministic.
  The [signal version](LogRank/TangentArity/Deficit.lean) also excludes
  m = 0 at a failed step. The [explicit parameter proof](LogRank/TangentChoice/README.md)
  chooses the same arity exponent for all steps. The split between
  small and large group counts uses the current level. Treating the
  entire factor S^(100 j) as paid by n^(j^A) at every level would
  lose uniformity for small j.
* In the [spectral estimates](LogRank/TangentCuts/README.md) the product
  of the mark dimension and the cutoff is bounded independently of
  that dimension. [The small-factor argument](LogRank/TangentFactor/README.md)
  distinguishes the original and changed laws. [Synchronizing the constants](LogRank/TangentChoice/Pair.lean)
  requires monotonicity in both the threshold and the overlap exponent.
* The [limit proof](LogRank/PPTLimit/README.md) chooses a subsequence of
  the probability tables before specifying the second encoder. This
  preserves the quantifier order even for varying message dimensions.
  [The integer choice](LogRank/PPTLimit/Product.lean) includes the case
  of zero Holevo information. These conclusions require the positive-data
  construction at this checkpoint.
* Fresh replay covered 36,794 local declarations across 2,742 modules.
  Of 1,585 reports, 1,577 give the standard triple, seven use nonempty
  proper subsets and one uses no axioms.

## 2026-12-13 22:14 UTC — Fixed-anchor reduction and universal coupling

* [The arity reduction](LogRank/TangentFinish/README.md) expands the
  actual complex field. The outcome with damping has no phase loss
  after taking the norm. The undamped outcome at zero level costs
  one. The remaining terms use the fixed-anchor estimate. The tail
  calculation pays the full squared norm raised to the tensor order
  on the exceptional event. All of this uses the single
  [grouping premise](LogRank/TangentArity/Grouping.lean).
* [Appending one message](LogRank/PPTAppend/README.md) bounds the
  potential by the second encoder's Holevo information. Dephasing
  the label proves nonnegativity by the same commuting-square
  estimate. [The simultaneous selection](LogRank/PPTSeek/README.md)
  fixes the table before the dimension of the second encoder and
  telescopes the differences of potentials. The verified universal
  statement permits zero information and gives the constant √2 in
  the error bound. The proof bypasses the draft contour integral.
* [The communication proof](LogRank/PPTSim/README.md) counts both
  row and column types, with exact bit encoders and decoders.
  [Equality](LogRank/PPTEquality/README.md) gives γ² n ≤ 4ab and
  γ√n ≤ a+b. Its matching upper bound is for fixed advantage
  strictly below one half. At zero error the lower bound still
  applies, and the construction makes no square-root guarantee.
* Fresh replay covered 37,414 local declarations across 2,809 modules.
  Of 1,622 reports, 1,614 give the standard triple, seven use nonempty
  proper subsets and one uses no axioms.

## 2026-12-13 22:25 UTC — Unrestricted bound via tangent operators

* [Fixed-anchor grouping](LogRank/TangentArity/README.md) completes
  the entropy recurrence. The overlap depends on the actual number
  q of factors, including the case of few diffuse slots. The argument
  keeps the bounds on the original covariance when the overlap uses
  a different law. The [matrix version](LogRank/TangentArity/Marginals.lean)
  also verifies the terminal-increment hypothesis, self-adjoint
  scalar tests and marginal inequalities for FΣFᵀ.
* [Search](LogRank/TangentCoarse/Main.lean) supplies the uniform
  constants and the one test needed for a whole block. Applying
  [the iteration](LogRank/TangentRun/Complete.lean) proves the rate
  exp(C log(2+r)^(1−c)) for arbitrary total Boolean matrices and
  every injective real encoding. The earlier conditional statements
  are intermediate implications in this proof.
* [Independent semantics](LogRank/TangentAudit/Transcript.lean) fix
  a public bit history and allow each next message to depend only
  on that history and one private input. A public decoder reproduces
  each real matrix entry. The fibers form a rectangle partition
  chosen before the joint distribution. This version holds for row
  and column types in arbitrary universes by rank-preserving reindexing.
  The proof checks both directions of equivalence in the original universes.
* [Comparison](LogRank/TangentRun/Universal.lean) covers every finite
  group and uses the actual rank of a restriction. The upper-bound
  function improves the earlier one by a factor tending to zero.
  It grows faster than each fixed power of log rank. No exclusion of a
  better protocol or proof of a polylogarithmic estimate follows.
* The focused replay of `LogRank.TangentRun.Universal` and the full
  replay of `Solution` both passed. The audit covers 37,729 declarations
  across 2,836 project modules. Of 1,639 reports, 1,631 use the three
  standard axioms, seven use nonempty proper subsets and one uses none.

## 2026-12-13 22:48 UTC — Unified statements and simultaneous reflection

* [Challenge](Challenge.lean) imports only Mathlib and contains the
  quantifiers for all seven core claims. [Solution](Solution.lean)
  proves their conjunction in `LogRank.challenge`. The constants
  precede the matrix dimensions and encodings. The rank is the
  Mathlib rank of the actual real matrix.
* For `paper/reflect.tex` at SHA-256
  `2a5b2752d80bdd666af02ba550800be7281b3462911942d15ac61231202883bd`,
  [reflection](LogRank/PPTMirror/README.md) gives a common state R,
  exact marginals G and Gᵀ, and absolute score error at most
  √(2 I(I : J | K)). Selection by convexity and compactness avoids
  evaluating the proposed integral. The proof does not identify R
  with that particular average. No invariance of the selected R under
  simultaneous permutations is required. The bound holds separately
  for every placement of the cut.
* [Flag removal](LogRank/PPTFlags/README.md) on a joint matrix
  involves partial transpose. The argument imposes closed linear
  tests on these matrices and proves positivity of the final output
  by first [extracting a separable limit](LogRank/PPTInfinite/README.md).
  [The one-group proof](LogRank/PPTBi/README.md) gives one mixture
  for every test, preserving both marginals. The constants are 11 for
  centered tests and 11/2 for probabilities. The latter requires both
  outcomes to be positive after partial transpose.
* [Directional moment bounds](LogRank/PPTWeighted/README.md) test
  both squares over their respective fixed-marginal families.
  [First variations](LogRank/PPTLinear/README.md) allow noncommuting
  perturbations and require a positive definite reference state.
* The full replay covered 2,944 modules. The project audit checked
  38,702 declarations. Of 1,664 reports from `#print axioms`, 1,656
  list the three standard axioms, seven list nonempty proper subsets
  and one lists none.

## 2026-12-13 22:58 UTC — Multiple extensions and bounded multiplicities

* In the several-group theorem of `paper/reflect.tex`,
  [the conditional information](LogRank/PPTCounts/Split.lean)
  is one difference of a bounded entropy profile. The two retained
  sizes on a group sum to its requested sample size. The window shift
  uses only the new-copy count. [Selection](LogRank/PPTCounts/Main.lean)
  precedes the choice of test and handles every ordered placement.
  [Sampling](LogRank/PPTSample/README.md) accounts for collisions of
  the underlying indices after doubling. No independence of the
  original quantum registers is assumed.
* [The quantitative theorem](LogRank/PPTMulti/README.md) gives 32√(QS)
  for centered contractions and 16√(QS) for outcome probabilities.
  A single mixture preserves every one-site marginal. The separate
  [uniform convergence proof](LogRank/PPTLimitMany/README.md)
  keeps the same exact constraints in trace norm via continuous
  correction at each limiting mixture. This qualitative proof gives
  no length threshold as a function of the error.
* [The verifier proof](LogRank/PPTVerifier/Complete.lean) treats a
  submitted density matrix of arbitrary entanglement. The measurement
  and the candidate mixture have separate quantifiers. For n proofs
  totaling L qubits and p an integer upper bound on the inverse gap,
  at most 1 + 2048 n(n+L)p² slots per proof suffice. This establishes
  the finite measurement simulation and its resource estimates.
  The circuit-uniformity part of the complexity-class assertion is
  outside this formalization.
* [Projective packing](LogRank/PPTPacking/README.md) gives a protocol
  for a rank-sized sample when an interpolation witness is supplied.
  A distinguishing sample always exists. A useful interpolation
  parameter for such a sample has not been established in general.
  On binary spectra the [multiplicity bound](LogRank/PPTPacking/Xor.lean)
  counts ordered representations of nonzero sums. Its dependence on
  κ excludes a general polylogarithmic conclusion.
* The project-wide audit checked 39,396 declarations across 3,023
  modules. Of 1,702 printed reports, 1,694 use all three permitted
  axioms, seven a nonempty subset and one none. Fresh replay passed.

## 2026-12-13 23:07 UTC — Directional packing and the role of rejection

* The [cubic inverse argument](LogRank/PPTCubic/README.md) proves the
  conditional sign-row estimate in `lower/angle-entropy.md` by a separate
  method. On a small ball, contraction against the fixed center
  recovers a slope from its tensor square. The resulting packing costs
  decrease quadratically with the radius. This avoids any assumption
  about the smallest angle. The proof uses an isotropic representation
  as input. It does not establish a uniform bound on κ or the sharper
  inverse-angle average proposed in that note.
* [Walsh variance](LogRank/PPTCubic/Main.lean) matches the ordered
  multiplicity hypothesis on nonzero sums. Keeping the zero sum would
  count the entire diagonal. The centered fourth moment removes it.
  [The resulting code](LogRank/PPTCubic/Main.lean) fixes all queries in
  advance and gives O(κ log²(1+r)) bits, including a final output bit
  for the protocol.
* For `paper/reflect.tex`, lines 493–527, [exterior basis constructions](LogRank/PPTWedge/README.md)
  implement the complex examples using a finite fourth-root
  decomposition. All ordered distinct pairs have the claimed score.
  Local states in the product bound may be mixed and may entangle
  their own copies. The one-sided example attains 2/3 exactly. Its
  [rejection effect](LogRank/PPTWedge/Rejection.lean) fails positivity
  under partial transpose for every k ≥ 2, which explains why the
  earlier approximation theorem does not apply.
* The audit checked 40,033 local declarations across 3,074 modules.
  Of 1,717 printed reports, 1,709 use all three permitted axioms,
  seven a nonempty subset and one none. Fresh replay passed.

## 2026-12-13 23:16 UTC — Entropy quotients and resampling

* The external input to `geometric/entropy-contraction.md` is now
  derived in Lean. The [entropic projection proof](LogRank/Marton/README.md)
  gives quotient entropy at most 12 times the doubling increment and
  log subgroup size at most 13 times the initial entropy. It treats
  all finite laws, including zero masses and the trivial group.
* For [Park's weighted-family theorem](https://arxiv.org/pdf/2610.38525),
  the [subgroup selection](LogRank/Park/Minimum.lean) depends on one
  component before its independent partner is sampled. The subgroup
  for their sum is used only as a comparison. This order is essential
  for averaged sparsity. [The four-sample proof](LogRank/ParkSamples/README.md)
  keeps all four laws distinct up to the final averaging. Together these
  estimates give 149 in place of 320 in Theorem 8.2. The proof avoids
  dividing by a zero mean entropy and supports zero index weights.
* For sections 1–3 of the discovery note, [contraction](LogRank/ParkWalk/Main.lean)
  chooses one subgroup before seeing the noise and obtains coefficient
  149/2 in place of 160. [Posterior resampling](LogRank/ParkTwo/README.md)
  treats arbitrary support and side information. The two new noises are
  independent even conditional on the original side information.
  [Numerical specialization](LogRank/ParkWalk/Small.lean) needs only
  the terminal walk's hidden entropy on the stated dimension range.
* The audit checked 40,409 local declarations across 3,117 modules.
  Of 1,740 printed reports, 1,732 use all three permitted axioms,
  seven a nonempty subset and one none. Fresh replay passed.

## 2026-12-13 23:25 UTC — Dyadic prices and full fibers

* The audit covers section 4 of `geometric/entropy-contraction.md` and
  the four claims in `notes/dyadic-walk.md`. [Fixed-sum data processing](LogRank/ParkFiber/README.md)
  retains the residual divergence of the sum of the marks.
  [Arbitrary pair weights](LogRank/ParkWeights/README.md) allow
  zero test masses and a restricted support. The separate
  [full-fiber argument](LogRank/DyadicPrice/README.md) sums over the
  entire generated group, including letters with zero spectral mass.
* The [minimum](LogRank/DyadicNoise/README.md) is attained on a compact
  sublevel set with a uniform positive lower bound on every noise mass.
  The generating support hypothesis is discharged again on each
  restriction. Stationarity includes differentiation of the translated
  numerator and the reference measure in every divergence.
* [The affine embedding](LogRank/DyadicRestrict/Main.lean) costs at
  most L^100139 in codimension for L ≥ max(1000, log(2r)).
  [The final theorem](LogRank/DyadicPrice/Main.lean) supplies one
  embedding and one noise law before any pair, total or test subgroup.
  [The truncated square](LogRank/DyadicSquare/README.md) has total
  squared error at most 192B/L⁸, B = exp(1 + 336 log(2r)/log L).
* At total zero, keeping the smaller error in the exponent gives
  ∑_{a≠0} exp(−2d(a)) ≤ 20/L⁴. Combined with stationarity, this implies
  [the bias inequality](LogRank/DyadicPrice/Bias.lean)
  (1 − p(0))/Z ≤ 64/L⁶. This estimate alone cannot turn high bias into
  exact constancy. No general short-square lower bound is claimed.
* The audit checked 40,966 local declarations across 3,167 modules.
  Of 1,778 printed reports, 1,770 use all three permitted axioms,
  seven a nonempty subset and one none. Fresh replay passed.

## 2026-12-13 23:49 UTC — A centered moment excludes small normalizers

* [The many-input extension](LogRank/ParkMany/README.md) bounds every
  ordered n-tuple fiber for 1 ≤ n ≤ L. Observing a coordinate and the
  sum of all other marks with extra independent noise gives two
  equally noisy readings. At total zero the divergence term vanishes,
  and the sum of all word weights is at most exp(1).
* A [block of b slots](LogRank/DyadicMoments/Blocks.lean) admits b
  distinct placements of one nonzero letter. Zero slots cost one.
  This amplifies a weighted return sum, which [bounds a centered
  convolution moment](LogRank/DyadicMoments/Compare.lean).
  The Walsh involution yields the exact [two-term formula](LogRank/DyadicMoments/Planes.lean).
  Even powers prevent cancellation, and the nonzero coefficient
  floor supplies the remaining lower bound.
* [The resulting theorem](LogRank/DyadicMoments/Main.lean) forces
  1/Z ≤ 170 log(2r)/L for a nonconstant regularized sign. This turns
  a sufficiently small Z into an exact constancy certificate under
  the stated minimization and subgroup hypotheses. It imposes no
  negative-type assumption.
* [Crossed-kernel comparison](LogRank/DyadicCND/README.md) requires
  positivity on the overlap and inequalities on all supported
  decompositions. Negative type of the price suffices for both.
  [The parity-tree implication](LogRank/DyadicMoments/Reduction.lean)
  at exponent 1/2 is conditional. Neither stationarity nor the earlier
  proof of the 2/3 exponent has been used to assume these hypotheses.
* The audit checked 41,191 local declarations across 3,197 modules.
  Of 1,805 printed reports, 1,797 use all three permitted axioms,
  seven a nonempty subset and one none. Fresh replay passed.

## 2026-12-14 00:04 UTC — Sharp distinctions in the dyadic tests

* [A law on four points](LogRank/DyadicExample/README.md) with masses
  (9,4,4,1)/18 has full support. A strict covariance inequality
  survives every dyadic squaring. Direct calculation violates both
  crossed-kernel tests for every positive number of scales. This
  excludes a shortcut that uses full support alone. The example
  carries no claim of optimality or subgroup regularity.
* [Clipping the Walsh spectrum of the price](LogRank/DyadicApprox/README.md)
  quantifies the error from the positive part. Combining all three
  estimates with the centered moment forces [three lower bounds](LogRank/DyadicNecessary/README.md)
  for a nonconstant regularized sign. These bounds apply to one law.
* [Rectangle identities](LogRank/DyadicRectangles/README.md) exclude
  two surviving splittings of four distinct letters and force a
  positive chance of opposite products in a single surviving splitting.
  This leaves room for cancellation. [A sparse operator estimate](LogRank/DyadicGram/README.md)
  controls the exponential of the KL price on the whole output group.
  It does not replace this kernel by Hellinger affinity.
* The audit checked 41,480 local declarations across 3,222 modules.
  Of 1,824 printed reports, 1,816 use all three permitted axioms,
  seven a nonempty subset and one none. Fresh replay passed.
