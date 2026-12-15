# Polynomial comparison with marked positions

[Spec](Spec.lean) describes a finite experiment. Two fresh records are
compared conditional on earlier records. Each has a label and at most D
marks. A mark is an input position together with its input value.
A monomial records the multiplicities of marks modulo four. In a product
of two squarefree monomials these multiplicities are 0, 1 or 2.

The proof uses three features of the experiment.

* For typical pairs the strong sets are disjoint, and their union is
  predictable from the input row and the sum of the fresh labels.
  The record of each label can be recovered from that union. See
  [Scene](Scene.lean) and [Assemble](Assemble.lean).
* Resampling the two labels at fixed sum preserves all earlier records,
  the union prediction and the joint test. [Resample](Resample.lean)
  proves the exact invariance. The conditional weights in
  [Reweight](Reweight.lean) account for the normalization of the
  ordered-pair fiber, including zero-mass fibers.
* The lower bound for the square of a polynomial applies to the single
  tests. The joint tests have small energy by cancellation on short
  lists. Orthogonality of labels and of distinct pair sums controls
  the discarded errors. The contradiction is [impossible](Abstract.lean).

[Agreement](Agreement.lean) verifies the compatibility of these tests
for irreducible character products. [LocalRecord](../LocalRecord/README.md)
supplies the single tests. The joint test uses the common remaining
factors, so the resampling identity holds even on atypical inputs.
