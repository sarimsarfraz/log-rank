# Short lists and marked outputs in a finite commutative monoid

The statement module is `LogRank.MarkedRows.Spec`. The law η is arbitrary.
No additive inverses or cancellation property are assumed. Operations that
need approximate cancellation take a separate decoder hypothesis.
All logarithms are natural.

`Scale d D n K L` uses D = 10¹¹ d, L = 10⁴ D², log K ≥ 10¹⁵ D²,
and exp(100 D) ≤ n ≤ exp(110 D). See `Scale.lean` for the complete list
of numerical hypotheses. The support hypothesis `Stretched.small` means
that at most K^d atoms have positive mass.

## Entropy and lists

* `short_observations` in `ShortList`
  obtains lists for both the sum of a subtuple
  and the subtuple itself. It uses `MonoidHeat.ShortBound`. If a proposed
  list misses too much mass, `Clip` clips the masses of the heaviest
  labels on each observation fiber. `Thin` realizes these submasses
  exactly by adjoining a single random bit. The projection to the
  original experiment preserves the weak-coordinate tests, and the
  retained experiment has large truncated entropy.
* `loss_bound` in `Loss` bounds the entropy loss of a sum of up to
  exp(10⁶ D) samples by L/8. `ListEntropy` bounds the entropy of the
  missed part separately using the support size.
* `pair_list` in `PairList` gives lists of ordered pairs with a given
  sum. The list size is at most exp(D/1000) and the error is at most
  3 K^(−1/100). The decoder is used to recover the other coordinate.

## Marked records

For an output slot j, the record stores the output label and a finite set
of pairs (input index, input value). It uses the strong input indices
`MonoidRows.J`, with the empty set as fallback if there are more than D.
The label is always retained.

* `few_J` in `Strong` bounds the probability of excessive arity.
  `good_book` in `Recovery` produces a `GoodBook` whose lists depend
  only on these marked sets. Each list has size at most exp(L/10)
  and the miss probability per output is at most exp(−L/4).
* A single deterministic map reconstructs two ordered records from
  their two ordered labels and the ordinary union of the marks. The
  failure probability is at most exp(−85 D) for each pair of indices.
  Except on a small event, every subset of the observed marks that
  lists a given label contains all of its true strong indices. This
  identifies the least such subset. No disjointness assumption on the
  marks is needed for this reconstruction.
* `exists_usable` in `Duplication` provides one decoder for all output
  positions with failure at most K^(−5) per position under the decoder
  and rare-bad hypotheses. Its conclusion uses `MonoidRows.Usable`.

## Conditioning on records

`exchangeability` in `Exchangeability` applies to any exchangeable
record tuple with iid label projections and single-record entropy at
most exp(D). `Selection` and `Conditional` telescope conditional entropy
and apply Pinsker to select two unrevealed slots after revealing fewer
than ceil(exp(50 D)) records. In `Marginal`, independence of the labels
before conditioning bounds the sum of their posterior relative entropies
by the information in the revealed records. Exchangeability makes the
remaining marginal laws equal, so this bound controls each of them.

The resulting `Balanced` pair has expected ℓ¹ distance at most exp(−23 D)
from the product of its two conditional marginals. The expected mass of
labels whose conditional density ratio exceeds exp(L) is at most
exp(−45 D). The chosen indices and revealed set are deterministic.
`balanced_records` in `Balanced` specializes this theorem to the actual
records using log K ≤ 10²⁰ D³ to control their entropy via support size.
