# Equality with two simultaneous messages

Import `LogRank.PPTEquality.Main` and open `LogRank.PPT`. The output theorems belong to `EqComm`.

| Theorem | Statement |
| --- | --- |
| `equality` | Derives `PPTSpec`'s `Equality` from `ProductBound`, with constant 1/4. |
| `lower` | Given `ProductBound`, both messages are nonempty and their lengths satisfy `γ² n ≤ 4ab` and `γ √n ≤ a+b`. |
| `upper` | Constructs a protocol for every `0 < γ < 1/2` with total cost at most `4(⌈2/(1/2−γ)⌉ + 1) √n`. |
| `matching` | Packages the lower and upper results. |

All lengths are in bits for classical messages and qubits for quantum messages. The lower bound applies to arbitrary complex message states and a binary measurement whose two effects are positive under partial transpose. The upper bound uses a random choice of a basis state at each sender and a deterministic Boolean predicate on the measured strings. No coupling hypothesis is needed for the construction. The endpoint of zero error is excluded from the upper bound.

## Lower bound

`Gap` compares the coupled score on each pair with the diagonal score in the **same column**. The output law has the original second marginal, so the mean diagonal score stays unchanged. Every mismatch costs at least twice the advantage. With coupling tolerance γ the mismatch probability is at most half.

`Information` and `Lower` use the uniform law on all n-bit strings. Boosting its product law on the diagonal by a factor of `2^n` gives a comparison weight of total mass at most two. The log-sum inequality bounds coupling information from below by `(n/2 − 1) log 2`. For n at least four this suffices. At every positive length, the smaller tolerance `γ/8` and the sharper information estimate of [PPTSim](../PPTSim/README.md) force both messages to have positive length. This covers the remaining small values of n.

## Upper bound

`Packing` and `Code` construct words on a square grid of side `m = ⌊√n⌋ + 1`. Symbols have t bits. For a new candidate word and one old word, write A for their number of agreeing coordinates. Averaging `2^(tA)` over all candidates gives at most `2^(m²)` by factoring the finite sum coordinate by coordinate. There are at most `2^n` old words. Some candidate therefore has `tA ≤ 2m²` against every old word. Induction builds the entire code.

`Classical`, `Intersection` and `Protocol` implement two independent uniform choices, one row of the first word and one column of the second. Each player sends a one-hot index and the selected symbols. The referee compares the entries at the common coordinate. The acceptance probability is exactly the fraction of agreeing coordinates. Equal words are always accepted. The choice `t = ⌈2/(1/2−γ)⌉` bounds acceptance on unequal words by `1/2−γ`.

`Upper` accounts for the two fixed-length messages of `(t+1)m` bits each, including their indices. A finite equivalence in `Protocol` realizes each message as an actual binary string. The proof is existential and makes no encoding-time claim.
