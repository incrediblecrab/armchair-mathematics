REPORT:
**No counterexample in the prescribed range.** None of the 12,393 eligible shape–content pairs had \(K_{\rho,a}=3\). The minimum was \(D+1\) for each tested degree, so no pair triggered a stretching test.

| \(D\) | Pairs tested | Minimum \(K_{\rho,a}\) | Witness \((\rho,a)\), trailing zeros omitted | Count by last-strip removal |
|---:|---:|---:|---|---:|
| 3 | 3,742 | 4 | \(( (2,1,1,1), (1^5) )\) | \(1+3\) |
| 4 | 5,690 | 5 | \(( (2,2,1), (1^5) )\) | \(3+2\) |
| 5 | 2,961 | 6 | \(( (2,1,1,1,1,1), (1^7) )\) | \(1+5\) |

The enumeration covered all specified block multiplicities with \(p+q+s\le7\), \(|\rho|\le20\), and every positive sorted content strictly dominated at each proper prefix. Counts used the paper’s horizontal-strip rule: remove a strip of size \(a_n\) in every interlacing way and sum the exact counts for the remaining content.

This rules out the proposed counterexample mechanism **within those bounds**. It supports, but does not prove, the general conjecture.
