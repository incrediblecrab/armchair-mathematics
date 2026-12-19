REPORT:

**No counterexample.** The exact value of \(\operatorname{ps}(X_T)\) at \(q=\tfrac12\) separated all **1,184,730** pairs of distinct equal-order cores expanded with the same rooted module. The search covered 32,810 products of orders 30–80. There were respectively 4, 15, 42, and 109 eligible rooted modules on 5, 6, 7, and 8 vertices.

For each module \(R\), I computed its root-color polynomial \(F_R(z)=z\prod_U(L(F_U)-F_U(z))\) over the rationals, where \(U\) ranges over child branches and \(L(z^k)=2^k/(2^k-1)\) sums over all root colors at \(q=\tfrac12\). With \(M_j=L(F_R^j)\), edge inclusion–exclusion on the core gives the exact product value \(s_{B,R}=\sum_{A\subseteq E(B)}(-1)^{|A|}\prod_C M_{|C|}\), where \(C\) ranges over components of \((V(B),A)\).

The last column is a compact certificate: for each core order, it is the product of \((s_{B,R}-s_{B',R})^2\) over all tested pairs, modulo \(1{,}000{,}000{,}007\). Every denominator was invertible, so each nonzero product certifies that **every pair in its row differs**.

| Core order | Cores | Pairs tested | Ties mod 10,007 | Certificate mod 1,000,000,007 |
|---:|---:|---:|---:|---:|
| 6 | 6 | 2,550 | 1 | 89,153,070 |
| 7 | 11 | 9,350 | 1 | 848,476,474 |
| 8 | 23 | 43,010 | 4 | 338,811,254 |
| 9 | 47 | 183,770 | 11 | 160,676,304 |
| 10 | 106 | 946,050 | 84 | 697,510,334 |

All 101 small-field ties disappeared at the rational evaluation. Since equal stable series would give equal values at \(q=\tfrac12\), the proposed same-module construction is **ruled out throughout the specified range**. This supports Conjecture 2.11 in that family; it does not settle the conjecture or compare products built with different modules.
