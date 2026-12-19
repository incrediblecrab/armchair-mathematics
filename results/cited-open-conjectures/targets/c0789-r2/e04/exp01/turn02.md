REPORT:

**No signed-factor exact cover of \(K_9\) exists.** All four pinned searches finished without a timeout. None found the 28 factors needed to cover the 252 adjacent-edge tokens and 756 signed disjoint-edge tokens. This excludes a counterexample at \(s=8\), independently confirming Theorem 2.8 at that order. It does not settle Payne’s conjecture for all \(s>3\).

| Pinned cycle type | Factors modulo reversal | Compatible with pin | Search nodes with 1, 2, 3, 4 factors selected |
|---|---:|---:|---:|
| \(9\) | 20,160 | 5,436 | 1, 182, 2,716, 6 |
| \(6+3\) | 10,080 | 5,472 | 1, 168, 2,484, 6 |
| \(5+4\) | 9,072 | 5,464 | 1, 142, 1,850, 0 |
| \(3+3+3\) | 1,120 | 5,508 | 1, 192, 3,006, 0 |

The search enumerated permutations of \(0,\ldots,8\) without 1- or 2-cycles, keeping the lexicographically smaller of \(p\) and \(p^{-1}\). The four pins exhaust the cycle types up to relabeling. At each node, the search took an uncovered token with the fewest remaining candidates and branched on **every** factor covering it. Across all four cases it visited **10,756 nodes**.

The compatibility pruning is necessary for any completion: the normalized quotient matrix \(W\) and its support \(B=|W|\) must satisfy \(W^\top W=9I\) and \(B^\top B=7I+2J\). Thus two factor columns must share exactly two edges, one traversed in the same direction and one oppositely. Since every order-8 plane normalizes to such a cover, this test imposes no extra symmetry assumption.
