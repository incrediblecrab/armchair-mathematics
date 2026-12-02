REPORT:

No counterexample was found. The five-exceptional-row proposal is ruled out for rows modulo **8 or 16**, at every dyadic row length, even if the partial rows are arbitrary sets rather than intervals. More precisely, a counterexample would need **at least seven partial rows modulo 8 and at least six modulo 16**, where *partial* means neither empty nor full.

This exclusion used Proposition 2’s necessary bound on the number of odd elements, then enumerated full, partial, and empty row patterns up to multiplication by odd units. Conditioning on independent subset sums gave inequalities on the partial-row densities; the resulting upper bounds were checked with rational arithmetic. Modulo 8, only two seven-partial-row patterns and the all-partial pattern survived. Even allowing all eight rows to be partial, a separate exact search ruled out two cyclic runs per row when endpoints align to four or eight equal blocks per row of dyadic length at least 16. Unaligned endpoints in the surviving patterns remain unresolved.

The antipodal search shows why eliminating one link was insufficient. At \(N=128\), every one of the 29,696 feasible one-run grid candidates and 12,665 feasible two-run proposals had **exactly 80 bad shifts among 81 selected elements**. An explicit tested family is \(N=128L\), with \(r+8t\) selected according to these inclusive endpoints:

| Row \(r\) | Selected \(t\) |
|---|---|
| \(1,4,7\) | \([0,16L-1]\) |
| \(0\) | \([4L,12L-1]\) |
| \(2,5,6\) | \([0,8L-1]\) |
| \(3\) | \([0,L-1]\) |

For \(L=1,16,2^{20}\), the exact interval verifier found \(|A|=81L\), exceeding the bound by \(L\), but the bad shifts were **exactly \(A\setminus\{64L\}\)**. The antipode was the sole clean shift. In particular, \(x=y=z=1\) gives the cube \(\{1,2,3\}\) in every member of this family. The evidence supports the conjecture within the tested interval families; it does not settle it in general.
