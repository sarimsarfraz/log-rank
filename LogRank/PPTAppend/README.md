# Appending one message to a label state

[Main](Main.lean) proves `LogRank.PPT.Block.append_statement` with
the interface in [PPTSeek.Spec](../PPTSeek/Spec.lean). The label law μ
and both families of message states have full support in this step.
[PPTLimit](../PPTLimit/README.md) removes these assumptions.

## The channel

For a first message state ρₓ take the factor Fₓ whose columns are
orthogonal eigenvectors scaled by square roots of their eigenvalues.
For the Kraus outcome i, [Slot](Slot.lean) maps the basis vector
(x,k) to the sum of (x,a,k) with coefficients Fₓ(i,a). The old
label and coordinate stay fixed. The product Dᵢ†Dⱼ is diagonal with
value ρₓ(j,i), so the channel preserves trace.

[Image](Image.lean) gives a positivity criterion for a channel.
[Extend](Extend.lean) computes the image of the identity and applies
that criterion. If the input state G has diagonal label blocks with
entries μ(x)pₓ(k), the output W has entries μ(x)λₓ(a)pₓ(k).
The λₓ are the eigenvalues of ρₓ. Thus the mean conditional entropy
of a label block increases by the mean message entropy.

## Entropy estimates

[Rotate](Rotate.lean) changes the Kraus basis to the eigenbasis of
the mean message. This preserves the channel and makes the outcome
law the spectrum of the mean. The entropy increase H(W)−H(G) is at
most the entropy of the mean. In particular the increase in the
information budget `bill` is at most χ(ρ).

[Dephase](Dephase.lean) pairs this channel with the channel deleting
entries between distinct labels. The two orders commute. Nonnegativity
of the four-entropy difference gives the lower bound
H(W)−H(G) ≥ E H(ρₓ). Consequently

    Φ(G,σ) = H(extend G σ) − H(G) − E H(σₓ)

lies in [0,χ(σ)]. The four-entropy difference for appending ρ and σ
is Φ(G,σ)−Φ(W,σ).

## Score identities

[Square](Square.lean) appends the two messages in either order,
permuting the newly added coordinates to obtain identical outputs.
[Initial](Initial.lean) reduces the score at zero to the same-label
mean. [Cross](Cross.lean) reduces the reflected score at z to a
sum over x,y with weights equal to the squared Frobenius norms of
the (y,x) blocks of G raised to z. A permutation of the two pairs
of test indices cancels the partial transpose in this formula.

The arithmetic mean at z and its complex conjugate uses the symmetric
table `paired G z`. The reflection certificate therefore controls the
difference of the original and the coupled scores. [PPTSeek](../PPTSeek/README.md)
iterates this certificate with the same table for all prospective
second encoders and tests.
