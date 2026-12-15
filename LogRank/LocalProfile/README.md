# A degree test on the composition factors of one group

[Condition G r B](Spec.lean) concerns only nonabelian simple composition
factors of G admitting a faithful complex unitary representation of
degree at most r². Each such factor must have logarithmic order at most
B or be alternating of degree at least seven. There is no condition on
the orders of the remaining factors.

[The profile theorem](../LocalProfile.lean) assumes that G itself acts
faithfully in degree at most r. It bounds all nonalternating composition
factors, including those of unknown minimum degree, by the same explicit
polynomial in B and log r as in the general primitive estimate.

[Basic](Basic.lean) proves that the degree test passes to subnormal
subgroups and to homomorphic images. It also proves closure under
extensions. The [primitive permutation](PrimitivePerm.lean) argument
applies the test to a simple direct factor of a minimal normal subgroup.
The [primitive linear](PrimitiveLinear.lean) argument applies the test to
each central quotient of a component, using its action on endomorphisms.

At an imprimitive step, the entire block stabilizer can have composition
factors that do not occur in G. Instead [Blocks](Blocks.lean) restricts to
the common kernel of the permutation action on the blocks. That kernel is
normal in G and has jointly faithful images on the individual blocks.
The permutation quotient and these images all inherit the degree test.
[The permutation induction](Perm.lean) and the final linear induction keep
the original parameter r fixed.
