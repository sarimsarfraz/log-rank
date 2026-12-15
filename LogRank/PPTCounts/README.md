# One length choice for every placement and test

Import `LogRank.PPTCounts.Main` and open `LogRank.PPT`.
For a separately symmetric state with one flag bit per site, the
theorem `Counts.select_lengths` chooses a retained prefix length ℓⱼ
between ⌈3kⱼ/4⌉ and kⱼ for every group. The requested sample sizes
mⱼ must fit even at the lower endpoints.

The theorem also gives a function D of the pattern of fair bits
selecting old or new copies. For each pattern there is a tensor cut
whose second side consists of precisely the selected new sites.
For **every** ordered placement of the sample in the retained groups,
D bounds the square root of twice the conditional mutual information
at this cut. Its mean over patterns is at most 4√(QS), with Q and S
as in [the multi-group statement](../PPTMulti/Spec.lean).

## Reducing to counts

[Entropy profiles](Profiles.lean) are indexed by a vector n of
lengths, one per group. Write full(n) for the entropy retaining A
and these sites and bare(n) for the entropy of the sites alone.
Separate symmetry makes both functions independent of placement.
[Fiber](Fiber.lean), [Partition](Partition.lean) and
[Reindex](Reindex.lean) justify the partial trace identities by
identifying the basis coordinates that have been discarded.

For a pattern with c old and q new sites per group define

    F(n) = bare(n−c) − full(n).

[Bound](Bound.lean) shows that |F(n)| ≤ Q on the needed domain.
The system with A and c flagged sites has dimension at most exp Q.
[Split](Split.lean) identifies the conditional mutual information
exactly as F(ℓ) − F(ℓ−q). Subtraction is componentwise. The sample
sizes guarantee that ℓ−q still contains the c old sites.

## Averaging

For each pattern, [Change](Change.lean) gives mean at most 8QS for
this nonnegative difference over the length choices. It applies the
[finite telescoping estimate](../PPTSample/README.md). Shifting the
window by qⱼ costs at most the range times qⱼ divided by the window
length, which is at least kⱼ/4. This avoids any independence assumption
on the quantum systems. Jensen's inequality and an exchange of the two
finite averages yield [a single length vector](Main.lean) before
any measurement is specified.
