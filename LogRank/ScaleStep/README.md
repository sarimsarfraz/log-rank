# The two compressions in one dimension step

[Frame](Frame.lean) gives sufficient inequalities for a single step
from k to k − 1. The conclusion of [step](Main.lean) is the entire
[NumericStep](../ScaleModel/NumericStep.lean) certificate, including
both fits, the two truncations and all scalar hypotheses used by the
[replacement argument](../ScaleModel/ReplaceSpec.lean). This part
of the proof handles the parameter choices. Proving the replacement
of mixed moments still requires a separate argument.

## What grows in a step

* G pays for the value bound, error, and algebraic factors independent of
  the current coefficient cap and slope. X also bounds the logarithm of
  the cap. V bounds the logarithm of the slope.
* F pays for raw norms. [Raw](Raw.lean) charges a **square** of the
  number of slots, since a raw power has to be raised to a further
  power to account for the active word. The term ξF is paid out of G.
* H controls the overall threshold for cuts and the cost of regularizing
  finite lists. All remaining changes of law must fit below the rate
  used to test the current residual. [Cost](Cost.lean) accounts for
  the gap reserved for these changes.

[Work](Work.lean) specifies every intermediate allowance. In order,
the two fits concern the [correction](Correction.lean) and the
[residual](Check.lean). The first [degree reduction](Reduce.lean)
raises the slope to the power 1 + 1/n. The [second](Second.lean)
uses the same power. The final log slope is bounded by
V(1 + 3/n) + 100X. This distinction matters when iterating the bound
over order n steps. Applying a fixed factor larger than one to V
each time could give exponential growth in n.

