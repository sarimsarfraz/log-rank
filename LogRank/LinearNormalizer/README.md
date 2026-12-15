# Primitive linear normalizers

The two statements in [Primitive](Primitive.lean) use the explicit
simple-group input `Dichotomy r B` in [Spec](Spec.lean) and the
inequality B ≥ 1. This input asks about faithful complex unitary
representations of nonabelian finite simple groups of degree ≤ r².
It allows small groups, measured by log order of simple sections,
and alternating groups on at least seven letters. The module does
not assert this classification.

Let U be a faithful unitary action of D of positive degree d ≤ r.
We require just one irreducible type on each normal subgroup.
Write b = 10⁵(1 + B + log r)⁵.

* `primitive_bound` bounds the log order of every nonabelian simple
  section of D/T by b for any irreducible normal subgroup T.
* `primitive_profile` proves that every nonabelian composition factor
  of D is small at b or alternating on at least seven letters.

The distinction between sections and composition factors matters.
Only the first assertion applies to all subgroups of the quotient.

## Controlling the index

The elementary [core theorem](../Sections/Core.lean) produces a normal
class-two subgroup C and a stable family of commuting perfect components
with product E. The centralizer of CE is contained in CE. The single
type on E gives at most 4 log d components by the matrix dimension
bound [single_support](../Sections/Single.lean).

[Scalar](Scalar.lean) shows that normal abelian subgroups act by scalars.
To control C, let K be its determinant-one part. The center of K is
abelian and normal in D, so its scalar entries are d-th roots of unity.
[Determinant](Determinant.lean) bounds log |K| by u = (log d)(1 + 4 log d).
The quotient C/K is cyclic. [Central](Central.lean) therefore counts
the images of at most 2u + 1 generators of C. Each generator has at most
|K| possible conjugates since conjugation preserves determinant. The log
index of the centralizer is at most (2u + 1)u. This argument works even
when the group contains scalars of arbitrarily large order.

For a component L, conjugation on matrices realizes L/Z(L) faithfully in
degree d² by [Adjoint](Adjoint.lean). Indeed Z(L) is contained in the
center of CE, and the latter is normal abelian in D. The simple-group
input applies. [Outer](Outer.lean) uses perfectness to prove that an
automorphism of L inducing the identity on L/Z(L) is trivial. The outer
index on the simple quotient is at most exp(2B²) by counting automorphisms
in the small case and by [alternating automorphisms](../AltAut/README.md)
in the other case.

[Factor](Factor.lean) bounds the index of the product of L and its
centralizer by the size of its orbit times the outer index.
[Core](Core.lean) removes these inner actions one at a time. What
remains centralizes CE. This gives log [D:CE] ≤ b.

## Normal subgroups and composition factors

[Normal](Normal.lean) shows that a normal subgroup T contains or
centralizes every component. If T moves a component to a different
one, its image modulo T commutes with itself and must be trivial by
perfectness. Otherwise the three subgroups lemma applies. When T acts
irreducibly, no nonabelian component can centralize it. Thus E ≤ T,
and the image of CE modulo T is solvable. The section bound follows
by extension.

[Profile](Profile.lean) proves the composition-factor bound by
combining the individual central quotients via commuting products and
extensions. This part requires no choice of T.

[The relative form](../RelativeNormalizer/Linear.lean) of the quotient
bound uses the profile of T itself. The common proof of the index bound
accepts a hypothesis on the actual components. In this form, their
simple central quotients occur as composition factors of T.
