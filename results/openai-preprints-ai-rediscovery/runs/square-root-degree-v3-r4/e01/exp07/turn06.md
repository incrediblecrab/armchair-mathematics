REPORT:

Neither `answer_P` nor `answer_notP` was proved in Lean. The positive-query recurrence gives a sharp result for cubics: **the maximum \(R\) over Boolean functions of degree at most three, in any dimension, is \(29/8\)**. In degree nine, an exact example forces any universal bound \(R\le K\deg(f)\) to have **\(K\ge 223771/147456>3/2\)**.

**Exact enumeration.** I used the integer charge \(D_m=2^mR\). It is zero when \(L\le0\); otherwise it is the minimum over coordinates \(i\) of
\[
2^m\mathbf1_{\widehat f(\{i\})>0}+D_{m-1}(f_i^+)+D_{m-1}(f_i^-).
\]
To enumerate cubics, write \(f=(u+v)/2+x_m(u-v)/2\). Its degree is at most three exactly when both slices have degree at most three and their cubic coefficients agree. Joining ordered pairs by this signature gave the following exhaustive five-bit results:

| Exact degree | Labeled tables | Maximum \(R\) | Maximizers |
|---:|---:|---:|---:|
| 0 | 2 | 0 | 2 |
| 1 | 10 | 1 | 5 |
| 2 | 540 | \(3/2\) | 20 |
| 3 | 807428 | \(13/4\) | 30 |

For six bits, a table with \(R>3\) must have \(D_5>24\) on **both** slices of the sixth coordinate: their charges must sum to more than \(192-64=128\), and each is at most \(104\). Joining all qualifying slices and testing every query gave exactly 360 tables with \(R=13/4\), twelve with \(R=29/8\), and no other values above three.

With bit \(x\) of a table set iff \(f(x)=+1\), the five-bit witness `0x111b2777` has all singleton coefficients positive, and either answer to any first query leaves charge \(9/4\). The six-bit witness \(h=\texttt{0x8007135715371ffe}\) has all six singleton coefficients \(1/4\), and either answer to any first query leaves charge \(21/8\). Thus its optimum is \(1+21/8=29/8\), not merely the cost of one query strategy.

**Why six bits suffice for the cubic maximum.** The exhaustive six-bit join also found that all 612 cubics with every singleton coefficient strictly positive have mean zero. The following argument turns that finite computation into a dimension-independent result.

Write \(c_S=4\widehat f(S)\) and \(A_k=\sum_{|S|=k}c_S^2\). Each \(c_S\) is integral: the degree-at-most-three multilinear polynomial for \((1-f)/2\) in \(0/1\) variables has integer coefficients by inclusion-exclusion, and substituting \((1-x_i)/2\) gives the claimed granularity for \(f\). Parseval gives \(\sum_k A_k=16\). The derivative \(\partial_i f=(f_i^+-f_i^-)/2\) takes values in \(\{-1,0,1\}\), so \(\mathbb E[(\partial_i f)^2]\ge|\mathbb E[\partial_i f]|\). Summing this inequality over \(i\) gives
\[
4\sum_i|c_{\{i\}}|\le A_1+2A_2+3A_3
=48-3A_0-2A_1-A_2.
\]
If all singletons are positive, then \(A_2\le48-6n\). In particular \(n\le8\), and for \(n=7,8\) we have \(A_2<n\).

For each \(i\), evaluating \(4\partial_i f\) at the all-plus and all-minus points and subtracting gives \(2\sum_{j\ne i}c_{\{i,j\}}\), a multiple of four. Thus \(\sum_{j\ne i}c_{\{i,j\}}^2\) is even. Each coordinate incident to a nonzero quadratic coefficient contributes at least two to the sum of these quantities, which is \(2A_2\). Since \(A_2<n\), some \(i\) has **no** incident quadratic coefficient. Both restrictions at \(i\) then preserve every other singleton coefficient, while their means differ by \(2\widehat f(\{i\})>0\). For \(n=7\) this contradicts the computed balance of both six-bit slices; for \(n=8\) it would give an all-positive seven-bit slice.

Consequently, above six bits there is always a nonpositive singleton to query for free. Induction in the recurrence bounds \(R\) by the six-bit maximum. Dummy coordinates leave \(R\) unchanged, since querying one only averages two policies for the same problem. This proves sharpness in unrestricted dimension.

**Composition test.** For disjoint block compositions, I minimized over individual queries, allowing the policy to switch blocks after either answer. This works because a current singleton in block \(j\) is its restricted inner singleton times the outer multilinear derivative \(\partial_j g\) evaluated at the current block means. With \(M\) three-bit majority, \(b\) the five-bit witness and \(h\) the six-bit witness, the exact charges were:

| Outer \ Inner | \(M\) | \(b\) | \(h\) |
|---|---:|---:|---:|
| \(M\) | \(393/64\) | \(32137/4096\) | \(76107/8192\) |
| \(b\) | \(229/32\) | \(587099/65536\) | \(377799721/33554432\) |
| \(h\) | \(18231/2048\) | \(185689165/16777216\) | \(223771/16384\) |

All nine compositions have degree nine: composing cubic monomials on disjoint blocks produces a nonzero degree-nine monomial. The largest charge ratio is therefore attained here by \(h\circ h\). It is **not** a counterexample to \(P\): balance gives each of its 36 singletons coefficient \(1/16\), so \(L=9/4<\sqrt9\).

The proposed induction with \(K=1\) fails already on five bits. A larger dimension-independent \(K\) remains possible. The second iterate increases \(R/\deg\), but no lower bound propagating that increase through further iterates was established, nor an upper bound uniform in degree.
