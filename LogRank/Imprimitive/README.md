# Passing from primitive groups to all finite linear groups

[The two reductions](../Imprimitive.lean) use the same bound on logarithmic
orders as their primitive linear and general permutation hypotheses.
The first reduction concerns the profile of all nonabelian simple
composition factors. The second bounds all nonabelian simple sections
of a quotient by a normal subgroup T acting irreducibly.

[System](System.lean) and [Isotypic](Isotypic.lean) use a normal subgroup
with at least two types to obtain a strictly lower-dimensional system of
blocks. The action on the labels is a permutation action. The stabilizer
of each block has a faithful image on the block. The common kernel of
the permutation action maps into each local image, and the family of
these maps separates points. For the profile reduction this argument
works for arbitrary faithful unitary representations, including reducible
ones.

When T acts irreducibly, it permutes the labels transitively and the
stabilizer inside T acts irreducibly on each block. After quotienting by
these local stabilizer images, the family of maps need no longer separate
points. [Blocks](Blocks.lean) instead proves that a commutator in one
local kernel agrees modulo T with an element acting trivially on the
corresponding block. [Projection](../Chief/Projection.lean) uses this to
control all nonabelian simple sections of the common kernel modulo its
intersection with T. [Extension](Extension.lean) combines this with the
bound on the permutation quotient.

# Permutation reductions

[Perm](Perm.lean) proves that both the profile estimate and the quotient
estimate follow from their primitive cases at the same cost. The profile
concerns nonabelian simple composition factors. The quotient estimate
concerns all nonabelian simple sections over a transitive normal subgroup.

For [several orbits](PermIntransitive.lean), the actions on individual
orbits jointly determine the permutation. For an imprimitive transitive
group, [PermGeometry](PermGeometry.lean) gives two smaller sets of points.
One consists of the translates of a chosen nontrivial block. The other
is the block itself. Every translate is also a nontrivial block.

[PermLocal](PermLocal.lean) takes the induced action of the setwise
stabilizer on each translate. A transitive subgroup acts transitively on
the set of translates, and its intersection with each stabilizer acts
transitively inside that block. [PermStep](PermStep.lean) combines these
facts with the same [block kernel argument](Blocks.lean) as the linear
reduction.
