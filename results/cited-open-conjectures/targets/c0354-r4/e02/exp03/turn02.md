REPORT:

**No counterexample.** At \((34,3,3)\), the six-cycle score class attains the product benchmark \(M=41{,}226^2=1{,}699{,}583{,}076\) exactly once: \((a,b)=(11,17)\) with \(h(c)=|c|-3\). Its acceptance rule is \(x+|c|\ge10\) and \(y\le7\), exactly the balanced \(17+17\) product. The best nonaffine score falls short by **38,608,108** sets. Requiring the score to distinguish two cyclic patterns of equal rank increases the gap to **190,346,728**.

| Bulk split \((a,b)\) | Maximum over all tables | Best nonaffine | Best distinguishing equal ranks |
|---|---:|---:|---:|
| (11,17) | 1,699,583,076 (L) | 1,660,974,968 (N) | 1,493,733,080 (P) |
| (12,16) | 1,406,852,891 (E) | 1,406,852,891 (E) | 1,406,852,891 (E) |
| (13,15) | 1,689,001,934 (L) | 1,652,386,355 (N) | 1,509,236,348 (P) |
| (14,14) | 1,406,733,805 (E) | 1,406,733,805 (E) | 1,406,733,805 (E) |

**Rebuild the witnesses.** In orbit-representative order `000000 000001 000011 000101 001001 001011`, the heights are `L=(-3,-2,-1,-1,-1,0)`, `N=(-1,-2,-1,-1,-1,0)`, `P=(-1,0,-1,-1,1,0)`, and `E=(-2,-1,0,0,0,-1)`. Extend by rotation and by negation under complementation; the self-complementary orbits `000111` and `010101` have height zero.

**Exact certificate.** Of all \(7^6=117{,}649\) assignments, 153 passed every cube-edge check, including 150 nonaffine tables and 126 distinguishing equal ranks. For each trace \(c\), the acceptance rule separates into \(x\ge\lceil(a+6-|c|-h(c))/2\rceil\) and \(y\le\lfloor(b-|c|+h(c))/2\rfloor\). Summing the corresponding products of binomial tails over all 64 traces gives the cardinalities above. For every displayed witness, minimizing over all \(64^2\) trace pairs gave exactly **3 common ones** and **3 common zeros** as the respective minima. This rules out the proposed score class as a source of a counterexample, not arbitrary \((3,3)\)-families.
