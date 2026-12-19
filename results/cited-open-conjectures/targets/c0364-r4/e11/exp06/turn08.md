REPORT:

**No counterexample was found.** For rectangular content \((d,d,d,d)\), \(6\le d\le9\), I exhausted 5,104,977,261 normalized pairs of skew blocks with at most four rows each, over all area splits and adjacent overlaps. Exactly 143,587,158 had \(H(1)=3\): **26,368,072 follow \(2M+1\)** and **117,219,086 follow \(\binom{M+2}{2}\)** for every \(M\ge1\).

The proposed mixed-label test was decisive in **88,896,427** cases with base contributions \(2+1\). In every one, the doubled endpoints contributed 3 and 1, the mixed label contributed **exactly 2**, and no other label contributed. To rule out a discrepancy *after* doubling, I checked exact integer dependences among tight tableau inequalities. They forced at least seven independent equalities in the nine-variable glued fiber for every retained pair. Thus its stretching polynomial has degree at most two, and the exact values \(H(0)=1,\ H(1)=3,\ H(2)\in\{5,6\}\) determine the stated law.

**Rebuildable mixed family.** For any \(d\ge6\), take \(P\) with row lengths \((1,1,d,d-3)\) and adjacent overlaps \((1,1,1)\), and \(Q\) with lengths \((1,d-1,2,d-1)\) and overlaps \((1,2,1)\). Pack \(P\) above and to the right of \(Q\) in disjoint columns. At \(d=6\) this gives
\[
(\lambda,\mu,\nu)=
\big((16,16,11,9,8,4,4,0),(6,6,6,6),(17,17,17,12,9,9,6,5)\big).
\]
At scale \(M\), the contributing labels are exactly
\[
\eta_j=(dM,(d-3)M+j,M,M-j),\qquad 0\le j\le M.
\]
The left tableau is unique at each label. On the right, the tableau of complementary content is determined by the number of threes in its third row; the allowed numbers are exactly \(0,\ldots,j\). The weighted sum is therefore \(\sum_{j=0}^{M}(j+1)=\binom{M+2}{2}\). For the \(d=6\) seed, all **524,672** compatible supports of width-one additions also retained a translated unimodular triangle for arbitrary positive multiplicities.

The separate four-straight-factor search likewise found no failure through normalized width 14; width 15 was only partially searched. The evidence favors KTT and rules out the proposed obstruction throughout the completed ranges, not for arbitrary blocks at larger widths.
