REPORT:

**No counterexample survived.** For all 20,214 rooted pieces of orders 8–13, I tested every unordered pair of distinct pieces with bridge length \(d=2,\ldots,6\) and output order \(|A|+|B|+d\ge21\). Across **1,021,255,070 pair-and-length comparisons**, only two tied at \(q=3\) modulo \(998244353\). Both separated at \(q=243\):

| Bridge length \(d\) | Output order | Full leaf-move difference at \(q=3\) | At \(q=243\) |
|---:|---:|---:|---:|
| 3 | 29 | 0 | 585652968 |
| 6 | 32 | 0 | 862969221 |

The difference tested was \(S_A L(B_Bh_d)-S_B L(B_Ah_d)\), with \(S_T=\operatorname{ps}(X_T)\). All denominators were invertible at both points. In fact, **\(q=243\) alone separated every eligible pair**. A nonzero residue certifies inequality of the stable specializations, not just of a finite-color truncation.

For the order-25 hosts `EEM|EEM|ND` and `EEM|EEN|MD`, the 80 distinct hub-rooted pairs with equal bin mass seven and \(M\ne N\) gave 21,689 distinct piece pairs when all rootings were allowed. **None of their 238,579 comparisons** for \(d=2,\ldots,12\) tied even at \(q=3\).

This rules out the proposed leaf move as a counterexample in the tested ranges. It supports Conjecture 2.11 without proving it or extending the exhaustive bound for all trees.
