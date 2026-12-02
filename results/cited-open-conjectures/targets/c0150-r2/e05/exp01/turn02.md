REPORT:

**No two nonisomorphic 23-vertex trees have the same stable principal specialization.** The enumeration produced exactly 14,828,074 unordered multisets of rooted limbs of total order 22, each limb of order at most 11. Every 23-vertex tree occurs exactly once because its centroid is unique.

| Exact filter modulo 998,244,353 | Unordered pairs excluded | Pairs remaining |
|---|---:|---:|
| Compare \(S_T(3)\) | 109,935,881,750,252 | 110,449 |
| Compare \(S_T(9)\) within the tied buckets | 110,449 | 0 |

Both evaluations were defined: \(D_{23}(3)\equiv855790170\) and \(D_{23}(9)\equiv883624942\). At \(q=3\), there were 14,608,837 singleton buckets, 108,790 doubles, 551 triples, and one quadruple. Over all 110,449 tied pairs, the product of \((S_T(9)-S_{T'}(9))^2\) was **448759401** modulo the prime. This nonzero product certifies that every remaining pair differs; none required the weight-253 coefficient comparison.

The order-23 collision hypothesis is ruled out. Together with the reported checks through order 22 and the fact that pole order at \(q=1\) recovers tree order, any counterexample to Conjecture 2.11 must consist of two trees of the same order **at least 24**. The general conjecture remains open.
