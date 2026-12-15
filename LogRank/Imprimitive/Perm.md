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
