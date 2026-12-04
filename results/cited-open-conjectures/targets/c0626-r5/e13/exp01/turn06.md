REPORT: No counterexample exists in the eleven-pair, seven-singleton family. Every such 29-term sequence in \(C_3^7\) has indexed count \(F(15,0)\ge 1\). Together with the supplied five-odd and smaller cases, this means a counterexample at \(k=5\) would need **at least nine distinct labels of odd multiplicity**. It supports the conjecture at this threshold but does not settle it.

After translating one singleton to zero, the exact kernel enumeration gave **4,413** rank-seven \([11,4]\) classes, not 3,705; the latter count belongs to \([10,3]\). For each kernel, the search applied the affine-line rule and rejected a singleton subset \(U\) when \(-\sum U\in R_{14-|U|}\cup R_{15-|U|}\). The two layers account for including or omitting the reserved zero.

| Pair rank | Kernel classes | Classes surviving pairwise pruning | Six-label completions inside the pair span |
|---:|---:|---:|---:|
| 7 | 4,413 | 226 | 0 |
| 6 | 635 | 4 | 0 |
| 5 | 21 | 0 | 0 |

The outside-span cases also close. When the paired labels have affine dimension one less than their linear rank, translating a paired label to zero puts all pairs in their affine direction space. For each quotient-zero singleton subset of size \(j\), the minimum indexed count in paired layer \(15-j\), over all target sums in that space, is a lower bound for its completions. Summing these bounds and minimizing over quotient profiles gave \(F(15,0)\ge(476,35,1)\) at quotient ranks \(0,1,2\) for the 27 rank-six classes, and \(F(15,0)\ge(18236,2966,136,1)\) at ranks \(0,1,2,3\) for the two rank-five classes.

Otherwise the paired labels affinely span their linear span. Translating an outside singleton to zero then raises the pair rank by one: rank six becomes the fully tested rank seven, and rank five becomes the tested affine-hyperplane case at rank six. Thus no outside placement remains untested.
