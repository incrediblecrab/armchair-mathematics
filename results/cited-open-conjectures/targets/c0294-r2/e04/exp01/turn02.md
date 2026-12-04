REPORT:

**No counterexample. Every regular five-partite tournament with common part size \(r=5,6,7,8\) contains a 2-balanced cycle.** The proposed local criterion holds: on five pairs, \(W\le2\) guarantees a Hamilton cycle. This settles those four cases of Conjecture 1.2, not the general conjecture.

The only case not covered by the existing certificate has two vertices of minimum semidegree 2 and all others of minimum semidegree at least 3. Up to reversing every arc, the two low degrees point out–out or out–in. Fixing their incident arcs up to relabeling gave 12 cases each for out–out and out–in in the same class, and 22 and 30 cases respectively in different classes. For each case, the SAT instance enforced outdegrees 3–5 at the other eight vertices and forbade every compatible directed Hamilton order. **All 76 instances were UNSAT**; an independent unit-propagation checker verified all 29,098 proof additions, including an empty clause for each instance.

| \(r\) | Sorted profiles tested | Unique maximizing profile | Upper bound on \(\mathbb E[W]\) | Guaranteed Hamiltonian vertex sets / all two-per-class sets |
|---:|---:|:---:|---:|---:|
| 5 | 12 | 2233 | \(1167/500\) | 22,200 / 100,000 |
| 6 | 18 | 3333 | \(68/25\) | 70,875 / 759,375 |
| 7 | 24 | 3344 | \(960/343\) | 273,861 / 4,084,101 |
| 8 | 33 | 4444 | \(28755/9604\) | 34,048 / 17,210,368 |

For each selected vertex, regularity forces its four host outneighbor counts to sum to \(2r\). I convolved the four exact two-draw hypergeometric distributions for every such profile and scored induced outdegree \(j\) by \(\max(0,3-\min(j,8-j))\). Ten times the maximum expected vertex score bounds \(\mathbb E[W]\) by linearity. All four bounds are below 3, so at least a fraction \(1-\mathbb E[W]/3\) of the sets have \(W\le2\). Each such set contains a Hamilton cycle using exactly two vertices per class. The expectation bound rises toward the cutoff, but even at \(r=8\) it still certifies 34,048 distinct vertex sets.
