# Iterated trace decompositions

The [sign path theorem](../MultiplicativeWalk/README.md) admits a
generalization. Bob can name several public subsets of rows, called
traces, at every move. A changing dimension threshold improves the
communication price. Ranks are ordinary real ranks of sign matrices.

## Results

Let N count the public traces, k ≥ 1 the traces per move, h ≥ 1 the
number of moves and d ≥ 1 an upper bound on the starting dimension.
Write L(N) = ⌈log₂(2+N)⌉.

* [Cost](Cost.lean), `dyadic_tradeoff`. For q a power of two, including
  one, pay 6khq L(N) bits plus any uniform cost through rank ⌊d/qʰ⌋.
* [Main](Main.lean), `trace_bound`. With the checked cube-root theorem
  this gives a uniform constant times

      (d log²¹(2d) (kh log(2+N))ʰ)^(1/(3+h)).

* [Applications](Applications.lean), `paths_bound`. For a multiplicative
  path with R generators replace kh log(2+N) by h log(2+R). The adaptive
  version has the same bound. The polynomial version permits columns of
  degree t and uses the dimension through degree t+h.
* `connected` gives O((d log²¹(2d) log(2+R))^(1/4)) + 1 for inner
  products with columns in a connected family of rank d. The extra bit
  pays for a row sign. The log exponent is 11/2 for polynomially many
  generators. `separated` applies to columns distinguished by usable
  generators.
* [Fixed](Fixed.lean) gives a fourth-root estimate for sums of k
  kernels on arbitrary traces, after adding a constant to the space
  to accommodate globally constant columns.
* [Equivalence](Equivalence.lean) characterizes sign log-rank by the
  existence of realizations with dimension below 2ʰ and polylogarithmic
  h, k and L(N). If b bounds all three parameters, the budget is 12b³.
  Existence at that size for general low rank remains open.

## The game

In [Game](Game.lean) the column agrees with a member of the current
public space on the current rows. At each move an adversary may restrict
the rows to any nonempty subset A. Constant columns finish immediately.
Otherwise Bob names k traces meeting A. Alice announces membership in
the first. On either resulting subset the column must permit h−1
further moves in the sum of the kernels of restriction from the space
on A to the k intersections. Repetitions are allowed. No private
decomposition is sent. At zero moves only membership is required.

[Sign](Sign.lean) and [Bridge](Bridge.lean) embed the adaptive sign
game. For the two levels of a sign generator χ, membership of f in the
sum of the two kernels is equivalent to membership of both f and χf
in the original restricted space. The two pieces are (f+χf)/2 and
(f−χf)/2.

## Changing the threshold

[Space](Space.lean) applies rank-nullity. Start on S with dimension u.
Use m ≥ 2. [Prune](Prune.lean) removes a nonempty trace intersection
of dimension at most (1−1/m)u as long as one exists. The threshold
uses the original u throughout this round. Each label is removed at most
once. Alice's label selects a deleted set or the surviving rows for L(N)
bits. On survival every usable trace has kernel dimension below u/m.
Bob names a constant case or a k-tuple in L(Nᵏ) bits. Alice sends the
membership bit. The sum of the kernels has dimension at most ku/m.
[Choice](Choice.lean) checks correctness on full rectangles.
[Reduction](Reduction.lean) gives the simpler fixed-threshold proof.

[Halve](Halve.lean) proves one stage starting below dimension 2r.
After m consecutive low moves dimension falls below r since
2(m−1)ᵐ ≤ mᵐ. A column move can occur even immediately before
the last deletion. Its continuation must fit the budget available
at the end of the stage.

[Dyadic](Dyadic.lean) uses scale q = 2ᵃ and offset 0 ≤ j ≤ h.
For terminal budget c through rank r the induction maintains

    dimension < qʰ 2ʲ (r+1)
    budget = c + 2kq(h+j)L(N) + h(1+L(Nᵏ)).

For j > 0 use m = 2kq. Completing a low stage decreases j by one.
A column move divides the dimension threshold by 2q, decreasing
both h and j by one. Its label and Alice's bit fit even after paying
the entire low-stage charge. At j = 0 the same threshold and budget
occur at scale q/2 and offset h, until q = 1. At q = 1, j = 0 or
at h = 0 the fallback applies. [Cost](Cost.lean) includes the bit for
announcing the answer.

## Optimization

Let A = kh log(2+N), and let z be the claimed bound without the constant.
Then z^(3+h) = d log²¹(2d) Aʰ. For z ≤ A the general cube-root estimate
alone is O(z). Otherwise [Balance](Balance.lean) takes the first dyadic
q ≥ z/A. Then q ≤ 2z/A and ⌊d/qʰ⌋ log²¹(2d) ≤ z³. The overhead
and terminal costs are both O(z). [Root](Root.lean) applies the
[cube-root theorem](../SongZhang.lean), including rank zero.
No constant in this optimization depends on h or k.
