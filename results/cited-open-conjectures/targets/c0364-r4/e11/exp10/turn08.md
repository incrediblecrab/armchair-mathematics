REPORT:

No counterexample was found. In every tested rank-eight circuit with \(H(1)=3\), the three base hives had six distinct pair sums, and exact enumeration of the doubled boundary found **exactly those six hives**. Thus \(H(2)=6\) in every hit.

| Minimal even-boundary circuits tested | Circuits with \(H(1)=3\) |
|---|---:|
| 164 column-Pieri generators, lengths through 6 | 20,559 |
| 716 generators after adding vertical strips and symmetries, lengths through 4, at least one new generator | 21,332 |
| 8,410 expanded generator boundaries, length 4, at least one outside the 716, spread-filtered | 38,526 |
| 716 generators, length 5, no spread filter | 163,058 |
| 1,400 multiplicity-one generators, length 5, at least one outside the 716, spread-filtered | 57,344 |

The spread filter required all three half-boundary spreads to be at least 3 and one to be at least 6. Counts are circuits, not distinct partition triples. In the expanded quartet search, all **99,300** choices of actual generator hives over the 38,526 hits gave split sums.

**The closest miss had \(H(1)=4\), not 3.** Take
\[
(\lambda,\mu,\nu)=
\bigl((4,3,3,1,1,1,1),\ (4,4,4,3,2,2,1),\ (6,6,5,5,3,3,3,3)\bigr).
\]
A nonsplitting doubled LR tableau, written left to right in each skew row and top to bottom, is
`1111 / 112222 / 2333 / 11233444 / 2244 / 3355 / 5566 / 346677`.
Exact enumeration gave four base tableaux; no pair, allowing repetition, sums to this tableau in row-by-letter multiplicities. Twelve tested length-five circuits exhibited nonsplitting at base count four; none did at three.

Short parity dependencies therefore **do find genuine nonsplitting**, but not under the conjecture’s premise in the tested ranges. The evidence supports the predicted value at scale two; it does not exclude longer dependencies, other generators, or failure at a later scale.
