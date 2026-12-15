# From a Stein identity to a simultaneous comparison

The [statement](Statement.lean) includes the real Stein error, the
base comparison and the trace error of a positive covariance correction.
The [conclusion](Main.lean) controls every allowed word of combined
length at most m. The [guard](Interface.lean) specifies the admissible
tests and makes closure under transposition and label replacement explicit.

[Noise](Noise.lean) factors four covariance blocks with two **different**
families of slopes. Their high–high block is the corrected covariance,
their two mixed blocks are the two ordered moments, and the base–base
block vanishes. These identities are enough for a recurrence because
the [polynomial inner product](../ScaleFock/README.md) pairs positions
on opposite sides.

[Step](Step.lean) eliminates one distinguished occurrence at a time.
[Loss](Loss.lean) pays for the sum over possible partners and the
correction error at every elimination. After transposing the test as
needed, this induction leaves no high occurrence. At the other end
the covariance becomes a single common positive covariance for
the new Gaussian polynomial coordinates.

The comparison is conditional on the Stein identity with the stated
error. That hypothesis involves actual observations under the new
law and a separate expectation over the source law. A comparison
under the source law alone would be insufficient. The
[Stein argument](../ScaleAdvance/README.md) supplies this hypothesis
in the [assembled model](../ScaleModel/Main.lean).

