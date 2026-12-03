REPORT:

No counterexample occurs among the contiguous Wagner blow-ups or after moving any one vertex of any such blow-up. The smallest possible longest red reflective alternating path had **10 vertices on \(K_{20}\)** and **11 on \(K_{22}\)**. A counterexample needed at most 8 and 9, respectively.

| \((a,n)\) | Contiguous orders with weights, modulo template symmetries | Minimum path score | Orders attaining it | One attaining word |
|---|---:|---:|---:|---|
| \((9,20)\) | 176,400 | 10 | 164 | `00022266633557774411` |
| \((10,22)\) | 70,560 | 11 | 46 | `0002226665554443377111` |

The obstruction survives deletion: after removing any single vertex from a contiguous word, the minimum score over all resulting words was already **9** and **10**, respectively. Reinsertion anywhere preserves that forbidden path. Scoring the reinsertions of the cores attaining those minima showed that even the best single move leaves the original minima of 10 and 11 unchanged.

The score used both starting orientations in an interval dynamic program. As an independent check, exhaustive subset enumeration on the two displayed words found **44 minimum-first and 111 maximum-first** red \(P_9^{\mathrm{alt}}\) embeddings on the first, and **30 and 33** red \(P_{10}^{\mathrm{alt}}\) embeddings on the second. Both had zero blue triangles, with blue defined by label differences \(1,4,7\bmod 8\).

The contiguous and single-move construction is therefore ruled out at both parameters. This is consistent with Conjecture 4.7; it does not settle arbitrary interleavings or the conjecture itself.
