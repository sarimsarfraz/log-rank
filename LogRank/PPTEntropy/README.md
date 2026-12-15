# Complex finite-dimensional entropy

[Diagonal](Diagonal.lean) proves that reading the diagonal in an
orthonormal basis gives a Shannon entropy at least the spectral entropy.
The argument applies scalar concavity of −x log x to the squared moduli
of the entries of a unitary matrix.

[Gram](Gram.lean) proves that AA* and A*A have equal entropy for every
rectangular matrix A of squared Frobenius norm one. The map A intertwines
the two matrices and hence the logarithms defined by their eigenbases.
Multiplication by the state removes the kernel terms. This supplies an
entropy upper bound from the squared norms of any list of columns with
the given sum of outer products.

[Concavity](Concavity.lean) works in the eigenbasis of the mean.
[Mixture](Mixture.lean) concatenates scaled eigenvectors to prove the
opposite bound with the entropy of the labels added. In particular the
Holevo information is nonnegative and is bounded above both by log
dimension and by label entropy.

For a trace-preserving channel with Kraus matrices Dᵢ, [Channel](Channel.lean)
applies the column bound to the columns obtained by mapping the weighted
eigenvectors of the initial state through every Dᵢ. The marginals of
their squared norms are the input eigenvalues and the probabilities of
the Kraus indices. [Classical subadditivity](Joint.lean) bounds the
entropy increase by the entropy of the latter distribution.
All sums include zero weights.
