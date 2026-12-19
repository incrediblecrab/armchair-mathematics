REPORT:

All eight boundary-swap words were **UNSAT** at \((a,b,n)=(8,4,24)\). None admits a coloring with \((I,R,C)=(0,0,0)\), so this family gives no counterexample to Conjecture 4.7.

For each word, the search used \(108-k_1^2-k_2^2-k_3^2\) adjacent-level bits and required a blue predecessor one level lower for every vertex above level 1. Every increasing blue path on four vertices must visit levels \(1,2,3,4\) in order. Thus a rise of two can safely be blue, and a \(1\)-to-\(4\) edge can be blue exactly when it closes no such path. These choices lose no avoiding coloring: adding safe blue edges cannot create a red path.

Both red orientations were checked on sorted eight-vertex subsets. Grouping by the number of unfixed edges in each red-path avoidance clause gave the following sufficient UNSAT cutoffs; \(*\) denotes either swap size.

| Swap sizes \((k_1,k_2,k_3)\) | Words excluded | Clause widths sufficient |
|---|---:|---:|
| \((*,*,2)\) | 4 | \(\le 2\) |
| \((2,*,1)\) | 2 | \(\le 3\) |
| \((1,*,1)\) | 2 | \(\le 5\) |

The exclusion is exact for these eight words. It does not exclude other height-four level words or establish the conjectured Ramsey number \(24\).
