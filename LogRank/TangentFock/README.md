# Adjoining a fresh vector of variables

The coefficient arrays have real entries. Rows in [Index](Index.lean)
are multiplicities x on a finite alphabet W, with ∑ xᵢ ≤ n.
The normalized monomial has denominator √(∏ xᵢ!). The columns in
[Basis](Basis.lean) embed these rows isometrically into the
[graded word space](../ScaleAlgebra/Graded.lean). The proof works
for the empty alphabet, which has just the constant monomial.

## Multiplication

[Product](Product.lean) adds the exponent vectors and inserts the ratio
of the three normalizing factors. The intertwining identity proves
that this sparse multiplication represents the original symmetric
product exactly. [Mix](Mix.lean) gives the operator norm bound
cₙ = (n+1)2ⁿ. It also writes the projected square B(X) as a fixed
linear map of the tensor of two copies of the flattened array X.
This map has the same bound when the physical projection P is a
contraction.

## A single trial

The new variables are indexed by U. Write J for inclusion of the
old monomials and L for multiplication by a single marked variable
followed by summation over the marks. [Axes](Axes.lean) proves
JᵀJ = I, JᵀL = 0 and LᵀL equal to the projection onto degrees
strictly below n. With R stored on U times the previous row space,
the update is

    X′ = JX + √s LR.

When R has zero top grade, [Step](Step.lean) gives
X′ᵀX′ = XᵀX + s RᵀR. [Attach](Attach.lean) proves the two
product identities needed to move multiplication by a fresh variable
past multiplication by an old polynomial. Thus

    B(X′) = J B(X) + √s L firstOrder(P,X,R) + s B(LR).

Here the row maps on the right have degree cap 2n where appropriate.
The last term is orthogonal to the old sector even after projecting
onto any total degree. [Main](Main.lean) retains the exact coefficient
one on the old squared norm, allowing a factor two on the squared norms
of each of the other two terms. The grade below zero is interpreted as
an empty incoming contribution.

This is a deterministic identity and estimate. The application to
repeated trials has to supply the top-grade condition, the comparison
of the first-order term with the action on B, and control of the
dimensions of the stored fields.
