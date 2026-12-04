REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean accepted `stable_coalition_loss`, `stable_pair_cuts`, and `fractional_face_cut` without `sorry`; no separate axiom audit was run.

`stable_coalition_loss` gives a constraint on any proposed counterexample. Choose a disjoint sensitive packing of the same cardinality that minimizes total block size, then maximizes the sum of squared block sizes. If shifting the base by a nonempty proper subset \(T\) of a donor block \(D\) makes exactly one other block \(L\) cease to be sensitive, then \(|L|+|T|\le |D|\), and flipping **any** nonempty subset of \(T\) at the endpoint of \(L\) restores the base color.

This gives a search filter: when \(|T|=|D|-1\), the unique lost block must be a singleton, and every coordinate of \(T\) is sensitive at its endpoint. For distinct donors charged to the same singleton, the sets \(T\) are disjoint, so their sizes sum to at most \(s(f)-1\): the singleton’s own coordinate is already sensitive there. This counting corollary was not separately formalized.

The missing object is a truth table with \(\mathrm{bs}(f)>s(f)^2\). The next step is to impose the singleton budgets in a search and explicitly encode shifts that lose two or more blocks; the unique-loss theorem does not constrain those shifts.
