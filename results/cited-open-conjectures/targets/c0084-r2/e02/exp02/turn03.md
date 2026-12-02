REPORT:

**No counterexample through \(\ell(w)=14\).** In affine \(\widetilde A_3\) with \(J=\{s_1,s_3\}\), the search exhausted 402 full-support maximal tops and 34,049 pairs \(x\le w\) in \(M_J\). Of the 18,088 pairs with \(q_w(x)=0\), exactly 368 had positive defect somewhere in \([x,w]\). **All 368 had a positive-defect upward reflection neighbor in \(M_J\).**

The proposed mechanism occurred, but never hid every witness. For 1,588 zero-defect pairs, some upward reflection destroyed both descents. Only 12 pairs had a **defective** such endpoint \(u\): eight pairs at top length 13 and four at length 14, giving 16 triples \((w,x,u)\). In every triple, \(z=us_1s_3\) was defective and was not a reflection neighbor of \(x\). Nevertheless, four of the 12 pairs had one defective eligible neighbor and eight had two. All 20 of those neighbors were covers; the search also checked every longer reflection jump.

Here is the complete match record up to the diagram symmetries \(s_i\mapsto s_{a\pm i\bmod 4}\), \(a\in\{0,2\}\). Each row represents four pairs. Write \(w_{13}=(6,5,7,-8)\), \(w_{14}=(14,-3,0,-1)\), and \(L=\ell(w)\). In each row \(d_w(x)=L\), and every listed \(u\mapsto z\) has \(x<u<z\le w\) and \(d_w(u)=d_w(z)=L+1\). The last two columns list **every** eligible upward neighbor by full interval degree.

| \((w,x)\) | Hidden endpoint \(u\mapsto z\) | Eligible, degree \(L+1\) | Eligible, degree \(L\) |
|---|---|---|---|
| \(w_{13},(2,1,4,3)\) | \((-1,1,4,6)\mapsto(1,-1,6,4)\) | \((3,1,4,2)\) | \((2,0,5,3), (2,1,7,0), (5,-2,4,3)\) |
| \(w_{13},(2,0,5,3)\) | \((-1,0,5,6)\mapsto(0,-1,6,5)\) | \((3,0,5,2), (2,-1,5,4)\) | \((1,0,6,3), (2,0,7,1), (4,-2,5,3)\) |
| \(w_{14},(2,1,4,3)\) | \((-1,1,4,6)\mapsto(1,-1,6,4)\); \((2,4,1,3)\mapsto(4,2,3,1)\) | \((2,0,5,3), (3,1,4,2)\) | \((2,1,7,0), (5,-2,4,3)\) |

Subword intervals agreed with the affine rank criterion for every top. Single-letter deletions, retaining nonreduced products, agreed with direct affine-transposition enumeration for all 2,059 windows in the length ball. The evidence supports the assertion in this range, not a general proof.
