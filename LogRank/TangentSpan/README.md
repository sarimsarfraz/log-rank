# Finite coordinates through the trial sequence

All dimensions in this argument count the size of a representation
of a field on the support of its law. The full space of monomials may
be much larger.

[Width](Width.lean) defines a representation by a fixed matrix and a
coordinate field. Dimensions add for sums and multiply for tensor
products. Passing to a smaller support and applying a linear map need
no extra coordinates. [Storage](Storage.lean) replaces a representation
by an orthonormal one using a reduced real singular value decomposition.
The normalization identity includes zero scale. A field bounded by zero
vanishes on the support.

[Capacity](Capacity.lean) assigns a final budget K^(D+1−je/2) to
grade j. Here e = 1/500. At positive grades only the fraction l/(NT)
may be used after l trials. [Control](Control.lean) proves the dimension
bounds for all named arrays, including the tensor square of the whole
array. The budget at the top grade is strictly below one. Integrality
of the representation size forces that component to vanish.

[Advance](Advance.lean) combines the dimension bounds with the
[graded energy calculation](../TangentFock/README.md). Each step gets
one quota at the receiving grade. The estimates on the first variation
and the new projected square are combined with the
[numerical recurrence](../TangentBudget/Step.lean).
[The trial proof](../TangentArray/README.md) supplies those estimates.
