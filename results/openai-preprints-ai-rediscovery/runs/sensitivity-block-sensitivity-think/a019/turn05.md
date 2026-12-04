REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean accepted `SaturatedCorner.saturated_blockSensitivityAt_le_ten` without `sorry`: if sensitivity is at most two on rejecting inputs and six on accepting inputs, then a rejecting input with two accepting neighbors has block sensitivity **at most 10**. The proof gives a set of at most 16 coordinates that every accepting block avoiding the two sensitive directions must meet at least twice. `saturated_surviving_mass` gives the same bound of 10 for fractional packings with unit coordinate loads. No separate axiom audit was run.

The missing counterexample on this route is a total function with those sensitivity caps and 13 disjoint accepting blocks at a rejecting input with **zero or one** accepting neighbor. Lean also accepted `three_dead_rows`: after a rejecting shift where both the original singleton and the mate of a sensitive pair accept, at least three of the 13 original blocks lose *every* accepting subset.

The next counting step is not Lean-checked. In a minimum-total-width 13-packing with one singleton, let \(T\) be total width and \(q\) the number of pairs. Each of the \(T-1\) nonsingleton coordinate shifts must lose a block, or the packing shortens. At most five of the \(2q\) pair shifts spoil the singleton; each remaining pair shift loses at least three blocks. The accepting block endpoints have at most \(78-T\) exterior sensitive directions in total, so
\[
T-1+2\max(0,2q-5)\le78-T.
\]
Since \(T\ge37-q\), this forces \(q\le7\). At \(q=7\) it forces \(T=30\): **one singleton, seven pairs, and five triples**, a concrete profile for the next search.
