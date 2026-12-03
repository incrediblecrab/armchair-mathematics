REPORT:
**Every length-85 sequence on eleven distinct points of \(C_9^5\) with all multiplicities at most eight has a 45-term zero sum.** This rules out the proposed \(B=0\) family as a source of counterexamples; it does not settle the conjecture in general.

Extending the 5,287 ten-coordinate classes gave 1,284,741 extensions and **74,855** eleven-coordinate classes up to permutation. Their orbit sizes summed to **1,506,472,167,928**, the exact number of labeled five-dimensional subspaces of the ternary sum-zero hyperplane. Each class had 12 reduced cap patterns, with these results:

| Mod-3 screen | Patterns |
|---|---:|
| A capped length-15 residue triples to a 45-term zero sum | 896,863 |
| Two length-3 residues triple to disjoint nine-term zero sums | 1,376 |
| Neither certificate | 21 |

Two disjoint nine-term zero sums suffice here. After reserving them, 67 terms remain. Tagging by \(1\) in \(C_{27}\) forces a zero sum of length 27 or 54, since \(D(C_9^5\oplus C_{27})=67\). In the 54-term case, tagging any 49 of those terms in \(C_9\) gives a zero sum of length \(9j\), \(1\le j\le5\). The larger of it and its complement in the 54-term zero sum has length 27, 36, or 45. Restoring zero, one, or two reserved blocks gives exactly 45.

The **21 misses** expanded to **295 exact kernel–deficit pairs** in five kernel classes. All 295 were settled by the first lift direction, \(a=(1,0,0,0,0)\). For every one of its 243 possible lift shifts, testing \(z=\pm(a+3v)\), \(v\in\mathbb F_3^5\), gave **at least 11 distinct** mod-9 kernel residues \(x\le m\) of ordinary coordinate sum 45. Each contributes \(\prod_i\binom{m_i}{x_i}>0\) to the paper’s indexed count. Nonspanning supports are covered by taking a spanning preimage via Smith form of the translated difference matrix and projecting the witness back. **No case remained unresolved.**
