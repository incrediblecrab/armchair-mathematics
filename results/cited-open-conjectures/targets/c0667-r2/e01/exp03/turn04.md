REPORT:

**No counterexample exists in the proposed mirrored-graft family.** All **6,929,575** admissible placements at orders \(21\le n\le199\) had a larger gap than the best balanced double comet of the same order. All but one had more than **\(15/2\) times** the best comet gap.

The closest case in that range has spine \(0,\ldots,10\), three leaves at each endpoint, and a two-edge pendant path at each of vertices \(1\) and \(9\). Its order is 21, and its gap is between **7.42 and 7.43 times** that of the best comet, \(C(5,11)\). Exact gap certificates are:

| Tree \(T\) | Lower bound on \(2^{60}g(T)\) | Upper bound on \(2^{60}g(T)\) |
|---|---:|---:|
| Mirrored graft | 11753115260342520 | 11753115260342524 |
| \(C(5,11)\) | 1583349458766424 | 1583349458766428 |

Moving those grafts inward made the comparison worse: at \(d=2,3,4\), the respective gap ratios lay in \((17.58,17.59)\), \((35.27,35.28)\), and \((61.14,61.15)\).

For the exact comparison, rational half-tree Perron-mass bounds and the paper’s comet upper bound (3.1) certified **6,927,298** placements above the \(15/2\) cutoff. For the remaining **2,277**, integer sign counts in the spine determinant recurrence isolated both leading adjacency eigenvalues at dyadic endpoints. The same calculation compared every admissible comet parameter at those orders; floating-point estimates only seeded the isolating intervals.

All **105** admissible placements below order 21 also lost; the closest there was \((n,L,k,s,d)=(15,6,2,2,1)\), with a gap between 3.52 and 3.53 times that of \(C(3,9)\). Together with the paper’s theorem for \(n\ge200\), this rules out the hypothesis at every order, without settling the conjecture for other tree families.
