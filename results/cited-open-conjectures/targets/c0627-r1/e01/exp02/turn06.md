REPORT:

**No counterexample was found.** At the conjectured threshold \(r(2q-1)\), every parameter tuple in the two finite searches below admits an \(rq\)-term zero-sum subsequence.

**Three positive shifts, \(r=5\).** For \(v=(1,a,b,c,d)\) and its first two right cyclic shifts, the search covered every \(v\) and every ordered cap profile \(0\le m_i,P_j<q\) satisfying \(2\sum m_i+\sum P_j=10q-5\).

| \(q\) | Cap profiles | Cap/vector tuples certified to contain a \(5q\)-term zero sum |
|---:|---:|---:|
| 9 | 35,403 | 232,279,083 |
| 27 | 103,414,740 | 54,958,832,840,340 |
| 81 | 245,648,561,694 | 10,574,365,099,292,905,374 |
| 243 | 551,532,041,360,421 | 1,923,073,318,467,202,761,592,821 |

Defect counts divisible by \(q/3\) sufficed for **every** \(v\) on more than 99.94% of cap profiles at each exponent. Single-shift choices closed the remaining cases.

For the proposed \(q=27\) starting profile, **the same defect triple \((0,0,9)\) works for all \(27^4\) vectors**. Each required axis imbalance has a lift of magnitude at most 9. On the third axis, the twice-shifted vector has entry 1, so either \(-9\) or \(18\) fits. Choosing the even total imbalance norm gives \(D\le54\). The required 126 axis terms therefore lie in \([D,192-D]\) with the correct parity; adding opposite pairs realizes length 126 exactly. The minimum indexed witness count using this fixed triple was `5883664809249831459108026523750000`, attained at \(v=(1,1,1,1,1)\).

**Two signed diagonals, \(q=9\).** With \(m_1=1\), both first entries 4, and all caps below 9, the first axis could always be kept balanced. After sorting the remaining axis caps and reducing coordinate differences up to sign, the exact interval test left **0 of 1,232,500** cases unresolved at \(r=5\), and **0 of 16,812,500** at \(r=7\).

The parity obstruction fails throughout these tested families. That is evidence consistent with Conjecture 1.1, not a proof for untested parameters.
