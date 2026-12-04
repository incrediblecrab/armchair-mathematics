REPORT:
**No counterexample: the exact maximum is 512 families’ members, of density \(512/2^{5q}=2^{-|B|}\), for every \(5+3+1\) pattern specified.** The 512 holes \(X\subseteq D\) attain the bound: their complements all contain \(B\). This rules out the hypothesis as a source of counterexamples, not the possibility of a counterexample for another \(B\).

I enumerated all 39 collision cases for \(6\le q\le18\), \(\gcd(q,5)=1\), and the five large-order representatives. For each hole I computed \(W(X)=\{t:X\subseteq D+t\}\). Translate a point of a nonempty minimum-witness hole to the origin and write \(P=W(X)\). An upper bound for its family is the exact pool count
\[
\#\{Y:W(Y)\cap P\ne\varnothing,\ |W(Y)|\ge |P|\}.
\]
The peaks below are upper bounds, not claims that all holes in a pool are compatible.

| Collision modulo \(q\) | Representative \((q,a)\) | Origin-normalized anchor masks with \(\lvert P\rvert\ge3\) | Largest pool |
|---|---:|---:|---:|
| \(2a=0\) | \((22,11)\) | 88 | 374 |
| \(2(a-1)=0\) | \((22,12)\) | 13 | 205 |
| \(a=-1\) | \((22,21)\) | 38 | 337 |
| \(a=2\) | \((22,2)\) | 13 | 205 |
| \(2a=1\) | \((21,11)\) | 17 | 226 |

All 39 small tables had the same peak as their respective collision type. The smaller admissible cases \((3,2),(4,2),(4,3)\) peaked at \(428,374,337\). No pool required branching. At \((22,11)\), the proposed square has exactly four witnesses \((0,0),(0,4),(11,0),(11,4)\), but its pool has only **246** holes. The peak of 374 instead occurs at \(X=\{(0,0),(0,2),(11,1),(11,2)\}\), with witnesses \((0,0),(0,1),(11,0)\). Its pool counts by hole size \(0\) through \(6\) are \(1,13,43,103,137,70,7\).

The five representatives suffice for \(q>18\). Writing \(A=\{0,1,a\}\), blocks through the origin use point columns in \(A-A\); witnesses for nonempty holes in those columns have shifts in \(A-A-A\). Thus every equality needed to reconstruct the local incidences tests \(i+ja=0\bmod q\) with \(|i|,|j|\le3\). Two independent such relations have nonzero determinant divisible by \(q\) but of magnitude at most 18. Hence only multiples along the listed collision direction occur; for the two nonprimitive directions, the primitive relation is excluded by \(a\notin\{0,1\}\).

Finally, one witness confines the family to one block, and the two-witness conflict matching gives the same 512 bound. With distinct ordered differences and at least three witnesses per hole, a multicolumn member fixes the horizontal placement. Every compatible multicolumn member must then avoid the singleton column and use just one point of the triple column to retain three witnesses. This gives at most \(31\cdot5+3\cdot31+1=249\) holes. Without a multicolumn member, normalization leaves at most seven possible columns, giving \(7\cdot31+1=218\).
