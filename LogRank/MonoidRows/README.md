# Coupling words in a finite commutative monoid

The namespace `LogRank.MonoidRows` uses an arbitrary finite additive
commutative monoid and law. See `Rows` for the exact definitions of the
joint law `draw`, the one- and two-coordinate posteriors `p` and `b`, the
averaged posterior `F`, the strong index set `J` and the hypothesis
`Decoder`. The latter recovers a random complement from a label and
total with error at most K⁻⁸. All subtraction of a coordinate is replaced
by an explicit sum over the remaining indices.

## Main results

* Import `LogRank.MonoidRows.Gap` for `select_scale`. The proof telescopes
  the conditional entropy loss and applies the short-list hypothesis.
  The posterior comparison in `Increment` allows several complements for
  a given label and total.
* Import `LogRank.MonoidRows.Symmetry` for `candidate_list` and
  `rare_collision`. The first produces lists depending only on the strong
  input positions, of size at most exp(D²/4), with success probability at
  least one half jointly with the bound of D strong positions. The
  second bounds intersection of the strong sets for two distinct
  output indices by exp(−50D²).
* Import `LogRank.MonoidRows.Duplication` for `exists_usable` and
  `usable_bound`. The predicate `Good` is arbitrary. The hypothesis
  `RareBad` bounds its failure for a walk of every length at most K³.
  See `Local` for the precise simultaneous witness and decoder conclusion.

## One conditional duplicate suffices

For an input position and an output position, write x and a for those
letters, u and v for their respective complements. Redraw both words
conditional on the other input letters and a. Let z be the newly drawn
input letter and w the new output complement. Then u+x=a+v and u+z=a+w.
Decoding a on the enlarged total gives v+z=w+x except on a controlled
exceptional event. This gives the algebraic witness in `Local`.

The same redraw proves symmetry. The identity `replica_formula` in
`Twins.Basic` gives z conditional mass proportional to η(z) p(u+z,a).
The three one-sided estimates in `Symmetry.Transfer` imply

    p(u+x,x) p(v+z,z) p(u+z,a) ≤ 8 p(v+z,x).

On the event where the first two factors have sufficient lower bounds,
averaging this inequality against η(z) directly controls the conditional
probability of the comparison. The third factor is exactly the weight
in the conditional mass. Thus the argument in `Symmetry.Compare` needs
no separate auxiliary draw and does not assume a cancellative operation.
