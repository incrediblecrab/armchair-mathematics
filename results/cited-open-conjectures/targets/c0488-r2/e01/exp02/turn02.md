REPORT:

**No counterexample exists in the specified cyclic family.** For \(d=3,m=4\), I tested all \(1{,}581{,}370\) parameter choices \(12\le n\le81\), \(A=(0,1,a,b,c)\), \(1<a<b<c<n\), using \(147{,}672\) affine-equivalence representatives. Of the \(61{,}439\) choices with finite base locus, none exceeded \(H'_{r-3}(3,4)\). Exactly \(2{,}950\) attained equality, at ranks \(r=4,5,8,9,10,12\). This rules out the proposed counterexample mechanism in the tested range, not a counterexample to the conjecture elsewhere.

The count used the **full base locus**, not just the orbit: \(50{,}514\) finite cases had more than \(n\) points. For each parameter, I computed \(r=35-|3A|\) and took the \((r-3)\)-rd allowed tuple in descending lexicographic order. On each coordinate support, a binomial with exactly one surviving term ruled out that support. Otherwise, a rank-deficient exponent-difference lattice meant positive dimension; a full-rank lattice contributed its exact index. The following certificates list every nonempty stratum, with coordinates numbered \(0,\ldots,4\).

| \(n\), \(A\) | \(r\) | \(H'_{r-3}\) | Full-support Smith factors | Other supports and counts | \(\lvert V(W)\rvert\) |
|---|---:|---:|---|---|---:|
| \(15,\ (0,1,2,4,8)\) | 20 | 19 | \(1,1,1,15\) | \(\{0\}:1\) | 16 |
| \(16,\ (0,1,3,8,9)\) | 19 | 21 | \(1,1,1,16\) | \(\{0,3\}:2\) | 18 |
| \(56,\ (0,1,3,8,24)\) | 5 | 63 | \(1,1,1,56\) | \(\{0,3,4\}:7\) | 63 |

At the proposed **rank \(19\)**, the allowed tuple is \((0,2,1,0,0)\), giving \(H'=2\cdot9+3=21\). Of \(1{,}576\) parameter choices at that rank, \(430\) had finite base locus, and **18 was the exact maximum**. Boundary points mattered enough to reach equality at rank \(5\), but did not produce the sought \(22\)-point example at rank \(19\).
