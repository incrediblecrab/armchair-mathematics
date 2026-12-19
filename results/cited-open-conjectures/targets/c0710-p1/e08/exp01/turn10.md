REPORT:

No counterexample. **The two curves have certified rational ranks 0 and 3, respectively.** The rank-zero curve rules out the original 13-index mask: no progression can hit even its six indices \(\{0,1,15,38,52,53\}\).

For \(E(A,B):y^2=h(h+A)(h+B)\), full 2-descent gave:

| Curve | \((A,B)\) | Global squareclass bits | Independent local constraints | Rank upper bound |
|---|---:|---:|---:|---:|
| First | \((52,570)\) | 16 | 14 | \(16-14-2=0\) |
| Second | \((27508,1482570)\) | 22 | 17 | \(22-17-2=3\) |

The second cubic uses \(h=51^2 23^2X/(4X+2809)\). Its upper bound is attained: the points \((-1470804,158040912)\), \((-1136637,660386097)\), and \((-1016158,684520980)\) have independent Kummer classes modulo rational 2-torsion.

On the first curve, good reduction gives 8 points modulo 11 and 44 modulo 41. Their gcd is 4, so the complete rational point list is \(O,(0,0),(-52,0),(-570,0)\). Solving \(X=x(x+53)\) at the three finite points gives exactly
\[
x\in\{0,-53,-1,-52,-15,-38\}.
\]
Thus **there is no \(x=a/q>0\)** to test against the remaining seven indices. Even \(x=0\) fails: the hits at 1 and 15 would require both \(q\) and \(15q\) to be positive squares.

**Coverage.** Among all 5,632 gcd-normalized sextets formed by three equal-sum pairs in \(0,\ldots,56\), the first curve had certified rank zero for 2,193 and the second for 64, with 56 overlapping. Complete torsion enumeration and exact rational-square tests gave **no positive six-hit slope for any of the 2,201 distinct shapes**, excluding 40,233 translated or dilated copies. Both curves had certified positive rank for another 3,332 shapes; 99 remained undecided.

The coverage rerun also establishes **\(Q(53)=Q(54)=12\)**. For \(q\le168\), exact integer-square tests found no 13-hit block among all 32,232 starts \(w^2\) satisfying \((w+12)^2-w^2\le56q\). For larger primitive \(q\), González-Jiménez–Xarles Table 2 permits at most ten hits in any 51-term window. Thirteen hits in 54 terms would therefore force hits at \(0,1,2,51,52,53\). The forced quartet \((1,2,51,52)\) requires an abscissa strictly greater than 50 on \(E(1,2500)\), but that curve has certified rank zero and its complete finite abscissae are \(-2500,-50,-1,0,50\). The benchmark attains 12 at both lengths.

The sextet method does not cover every mask. For example,
\[
\{0,3,5,10,14,17,28,33,39,48,54,55,56\}
\]
has **no pair sum occurring three times**, so even settling the remaining 99 rank cases cannot exclude it by this test. It is an index set, not a progression; its status against the full earlier short-quintet list was not verified. The experiment strengthens the evidence for the conjecture without settling it.
