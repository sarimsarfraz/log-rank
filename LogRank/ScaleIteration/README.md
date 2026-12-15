# From one dimension step to a common polynomial model

[Promise](Promise.lean) is the recursion over the numerical certificate.
For a given [collection](../ScaleModel/Family.lean) it produces one law
and one polynomial family controlling all tests within the weight budget.
A field at grade i carries weight i − 3.

1. [Packing](Packing.lean) and [Start](Start.lean) put the active fields
   in one direct sum. The lower fields are retained without modification.
   A comparison may involve both kinds. [Guard](Guard.lean) checks that
   the weighted labels are legal when a position changes role or the
   two sides of a test are exchanged.
2. [Pass](Pass.lean) runs forward through a decreasing sequence of
   dimensions. At each step it [records](Record.lean) the linear map
   and the chosen covariance for later use. The [terminal proof](../ScaleTerminal/README.md)
   returns an approximation for the resulting family.
3. The same pass proof now reconstructs a model on the final law.
   [Recover](Recover.lean) introduces a fresh polynomial variable block
   for each covariance. [Degree](Degree.lean) accounts for the one
   extra degree at each insertion. [Unstack](Unstack.lean) projects
   back to the original family, including the retained fields.
4. [Single](Single.lean) uses a **maximizing** contraction to deduce
   a nuclear norm estimate from the tested comparisons. For one input
   field, [Main](Main.lean) applies it to the word of length one and
   the repeated word of length two with the same law and coefficients.
   [ScaleCommon](../ScaleCommon/README.md) covers general families
   and pairs of words.

