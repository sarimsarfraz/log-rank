# Entering the block iteration

[Start](Start.lean) puts a physical row t(x) on the unique monomial
over the empty set of variables. This keeps the row norm and the
weighted nuclear norm for every right multiplier. It uses at most
dim V coordinates and has zero width in every positive grade. If P is
symmetric and annihilates the tensor square of t(x), then the initial
projected square vanishes too.

[Metric](Metric.lean) passes from the monomial representation to
orthogonal symmetric tensors. Multiplication by the basis matrix
preserves Gram matrices, including the Gram matrix obtained after
stacking with probability weights. The identity for products carries
the projected-square bound through this map. Applying
[the metric construction](../TangentSeed/Prepare.lean) in those
coordinates and transporting back gives the same metric and the
strict variance lower bound in monomial coordinates.

[The scalar estimate](../TangentBudget/Step.lean) applies at each
subsequent step. The squared first variation splits into the previous
grade energy, the product defect and the compression error. For every
admissible degree m, the squared factor m to the power −0.225 is at
most m₀ to the power −0.4. The quadratic variation adds a term
proportional to the squared step size. Together these fit the
inhomogeneous term in the projected energy recurrence.
