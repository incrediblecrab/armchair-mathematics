REPORT:
Neither seed nor any of its cyclic lifts is a counterexample. For both proposed \((A,C)\), every \(k\ge1\) coprime to \(11\), and every fiber size \(r\ge1\), the exact maximum is \(2^{r(3k+3)}\) holes, giving density \(2^{-r(8k-3)}=2^{-|B|}\). Only principal families attain it.

At the two \(\mathbb Z/22\) seeds, the unrestricted computation gave:

| Complement \(D\) in cyclic coordinates | Eligible holes | Distinct witness masks | Largest family with no common witness | Overall maximum |
|---|---:|---:|---:|---:|
| \(\{0,1,2,3,4,6,11,12,14\}\) | 9,164 | 353 | 141 | 512 |
| \(\{0,1,2,4,6,11,12,13,16\}\) | 9,021 | 320 | 134 | 512 |

For this computation, the mask of a hole \(X\) was exactly \(\{t:X\subseteq D+t\}\). Two holes are compatible precisely when their masks meet. I maximized the weight of pairwise-meeting masks with empty total intersection, weighting each mask by its number of distinct holes. I also expanded each winning nonprincipal family and checked that every pair of maximal holes, including each diagonal pair, had its union in a translated block.

For the lifts with \(2\le k<14\) and \(1\le r<8\), a counting certificate sufficed. If \(P\) is a smallest mask in the family, every other mask must meet \(P\) and have size at least \(|P|\). I counted this pool using the stated row-signature weights, removing duplicate counts by assigning a hole to its first common witness when needed. For \(|P|\ge2\), the largest pool-to-principal ratio across these parameters was **\(338/512\)**, at the second seed; for \(k\ge3\), even the certified upper bounds were at most \(115/256\). A singleton mask forces a principal bound immediately.

The infinite tail is also strict. In a nonprincipal family, a three-star hole cannot occupy a marked row: that would fix its unique witness. All three-star holes must therefore use the same three full rows, contributing at most \(2^{3rk}\). Every other hole misses a second occupied column in at least one full row. Counting it by a containing block and a choice of that row gives the total ratio bound
\[
2^{-3r}+33k^2\,2^{-r(k-1)}.
\]
For \(k\ge14\) this is at most \(1873/2048\); for \(k\ge2,\ r\ge8\) it is at most \(8650753/16777216\). Finally, at \(k=1\) distinct blocks overlap in at most four quotient points, so all nonsingleton-mask holes together number at most \(55\cdot2^{4r}<2^{6r}\) for \(r\ge3\). Direct computation settles \(r=1,2\).

This rules out the proposed construction, not the general conjecture.
