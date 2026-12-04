REPORT: Neither `answer_P` nor `answer_notP` was proved. No counterexample was constructed.

Lean accepted `MixedGrid.forget_side_prices` without `sorry`: from a finite seed with positive side prices, budget \(s\), and more than \(s^2\) accepting block occurrences, it constructs, for every \(R\in\mathbb N\), a seed with unit side prices, budget \(t\), and more than \(Rt^2\) occurrences. The squared coordinate-load constraints are preserved. No separate axiom audit was run.

Lean also accepted `PriceFaces.expensive_block_mass`. At a rejecting origin with an accepting singleton \(i\) of price \(w_i\), blocks that contain \(i\) or use only coordinates priced above \(s-w_i\) have total packing mass at most \(w_i^2+s(s-w_i)\). Thus a counterexample of mass \(W>s^2\) must place **strictly more than \(w_i(s-w_i)\)** mass on blocks that avoid \(i\) and contain a coordinate priced at most \(s-w_i\).

The missing object is one explicit legal seed with strict excess. The next search can discard a proposed price profile before filling the truth table: for every accepting singleton \(i\), the coordinates \(j\ne i\) with \(w_j\le s-w_i\) must have \(\sum_j w_j^2>w_i(s-w_i)\), or their combined capacity cannot carry the required mass.
