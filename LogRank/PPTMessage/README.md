# Product messages and calibrated tests

Import `LogRank.PPTMessage.Main`. All declarations lie in `LogRank.PPT`. The message spaces are finite complex spaces. A binary measurement has two effects positive both before and after partial transposition. A test can have negative scores.

| File | Purpose |
| --- | --- |
| `Score`, `Effect` | `Test.score_le` bounds absolute scores by one. `Measurement.test`, `Measurement.nonneg` and `Measurement.le_one` give the corresponding statements for effects. |
| `Tensor`, `Diagonal`, `Product` | Products of states, their diagonal statistics in product bases, and `State.entropy_tensor`. |
| `Holevo` | `holevo_tensor` bounds the information in a product of two messages with a common random label by the sum of their individual Holevo informations. |
| `Operations`, `Repeat` | Reordering tensor factors, preserving contractions, and testing independent copies with product scores. |
| `Tagged`, `TagScore`, `Bit` | A private bit of prescribed mean centers the referee's score. Two copies give a squared difference. |
| `Swap` | `Decides.exchange` interchanges the players, using ordinary transpose to relate the two choices of factor for partial transpose. |

For `holevo_tensor`, take eigenbases of both marginal means and inspect the diagonal of the joint mean in their product basis. Its Shannon entropy bounds the joint von Neumann entropy from above. Its two marginal entropies are exactly those of the two mean states. Subtract the mean conditional entropies using additivity on each product state.

For `square_score`, fix a measurement `T` and let `q` be the score of a reference first message and the given second message. Append a bit of mean `q` to the second message. The two diagonal blocks of the new test are `T` and `T - 1`, so its score is the original score minus `q`. The negative block is allowed because the coupling theorem applies to Hermitian contractions. The paired test on independent copies squares this difference. The reference message only defines a probability in the second encoder. The referee never sees the input label.

The use of this test to bound communication appears in [PPTSim](../PPTSim/README.md).
