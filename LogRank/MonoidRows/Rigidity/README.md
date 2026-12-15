# Recovering parent sets from a sum

The theorem `LogRank.MonoidRows.slot_exists` builds one function of the
input word X and the sum of two output labels. For each fixed pair of
distinct indices j,k the conclusion holds with probability at least
1 − exp(−40D²) under `draw`. The output is the union of the two sets
of strong input positions, which are disjoint and have size at most D
each. The guarantee is per pair. It does not require a simultaneous
probability estimate over all pairs.

The weak list for position i depends on X away from i. It consists of
labels with forecast at least exp(−L), hence has size at most exp L.
From it form a second list by applying the length-one decoder to a
listed partner and a sum of two listed labels. This costs at most
exp(3L) guesses. With high probability, weak positions see their label
in the first list, while strong positions see it outside the second.

Consider two pairs with the same sum and disjoint parent sets within
each pair. Suppose that position i belongs to the first label of one
pair and to neither label of the other. The two labels of the other
pair and the partner in the first pair are all weak. The decoder
would then put the first label in the second list, contradicting
strength. Both directions of decoding are required, so this also
applies after interchanging the labels.

The argument requires only a finite commutative monoid. It uses no
cancellation by subtraction. A slot is chosen from any pair satisfying
the proved conditions at a given sum, and is empty at all other sums.
No bound on the number of pairs at a sum is needed.
