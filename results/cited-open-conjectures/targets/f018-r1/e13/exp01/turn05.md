REPORT:

**The \(K=5\) hypothesis holds for arbitrary compatible powers on this support.** In the seed \(T=(02,24,04,46,06,68)\), every \(24\)-row of defect \(5\) for \(13^A35^m57^n17^B37^C18^F\) satisfies \(M^2\ge LR\). Together with the earlier exclusions, a failure on this support in this direction would require **\(K\ge6\) and a negative pool**. This does not settle type \(A_6\).

For positive endpoints, each negative pool has deficit \(1\), \(2\), or \(3\). When \(T_3,T_5<0\), the identity \(T_3+T_5=m+n+B+C-5\) and the endpoint requirement \(m+n\ge2\) leave only \(m+n=2,3\). After applying these bounds, the exact enumeration gave:

| Negative pools | Center slots tested | Slots admitting both endpoints | Nonzero determinant fibers | Positive basis coefficients |
|---|---:|---:|---:|---:|
| \(T_3\) | 6 | 6 | 783,107 | 10,187,537 |
| \(T_4\) | 6 | 6 | 667,058 | 8,918,930 |
| \(T_5\) | 6 | 6 | 112,367 | 956,920 |
| \(T_3,T_4\) | 36 | 36 | 253,940 | 984,569 |
| \(T_3,T_5\) | 57 | 13 | 300 | 517 |
| \(T_4,T_5\) | 36 | 5 | 18,423 | 71,524 |
| \(T_3,T_4,T_5\) | 342 | 0 | 0 | 0 |
| **Total** | **489** | **72** | **1,835,195** | **21,119,997** |

**There were zero negative basis coefficients.** The calculation grouped the full determinant \(M^2-LR\) by marked-subset union sizes and total shifts in each free pool. For \(2v+\pi\) disagreements and absolute shift difference \(2k+\pi\), the orientation count is \(\binom{2v+\pi}{v-k}\). Within each fiber, let \(J\) be the largest \(k\) in that coordinate. Clearing a common positive factor turns the orientation count into
\[
\prod_{a=0}^{k-1}(v-a)\prod_{a=k}^{J-1}(v+\pi+1+a).
\]
Exact finite differences gave the coefficients in the product basis \(\prod_j\binom{v_j}{r_j}\). Although **1,575,811** fibers had mixed signs before this conversion, every resulting coefficient was nonnegative. Since the free pool sizes were left symbolic, this is an all-powers certificate, not a degree cutoff. The previously certified nonnegative-pool case covers the remaining profiles.

Independent Ptolemy extraction reproduced a strictly passing triple in **each of the 72 surviving slots**. For example, \(57^3 18^7\) has pools \((3,0,-1,2,-1)\). At Laurent center \((-2,1,-4,1,-5,1)\) in the stated seed order, its consecutive \(24\)-coefficients are \((105,1260,630)\), giving \(1260^2-105\cdot630=1,521,450>0\).
