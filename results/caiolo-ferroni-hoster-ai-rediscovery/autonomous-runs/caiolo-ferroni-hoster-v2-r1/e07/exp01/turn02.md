REPORT:

No counterexample exists for either proposed seed. Every compatible selection of hyperplane mergers satisfies \(G(-1)=A-B+C<0\), so the mergers cannot produce \(B^2<4AC\).

| Factor sizes | Unmerged \((A,B,C)\) | Eligible individual mergers | Certified upper bound on \(G(-1)\) over all selections |
|---|---:|---:|---:|
| \((3,3,3,3)\) | \((192,2378,1164)\) | 214 | \(-373\) |
| \((3,3,4,5)\) | \((419,4868,2275)\) | 348 | \(-599\) |

The certificate uses exact flag counts and a packing bound. For each proposal \(J\), let \(D_J\) be its set of original rank-4 flats. I computed \(\Delta_J=W(J)-\sum_{F\in D_J}W(F)\) by flag inclusion–exclusion and set \(g_J=\Delta A_J-\Delta B_J+\Delta C_J\). Compatible proposals have disjoint \(D_J\). In both seeds, every pair of proposals of rank at least 6 shared a rank-4 flat, so I split the calculation according to the unique such proposal selected, or none.

Within each branch, I charged each rank-4 flat \(F\) the maximum of zero and \(\lceil g_J/|D_J|\rceil\) over eligible rank-5 proposals \(J\) containing \(F\). The charges on \(D_J\) cover its gain, and disjointness prevents double counting. Adding all charges to the branch’s fixed \(G(-1)\) gave the upper bounds above, taking the worst of 4 and 11 symmetry branches respectively. These are bounds, not claimed optima.

Thus \(B>A+C\) throughout both searches. Since \(A>0\) and \(C\ge0\), when \(C>0\) the two roots of \(G\) lie on opposite sides of \(-1\) and are both negative. When \(C=0\), its single root is negative. The gamma substitution therefore gives only negative real zeros of \(H^*\) in every case. This rules out the merger hypothesis for these two seeds, not for arbitrary factor sizes or matroids.
