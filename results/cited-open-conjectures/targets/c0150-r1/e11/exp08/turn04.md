REPORT:

No counterexample. The unrestricted stable principal specialization distinguishes all **1,890 order-169 trees** in the 945 inventories, including comparisons across inventories. It also distinguishes the **order-297 cut-matched pair**. This rules out the proposed trades at the specified parameters, not for trees in general.

I computed \(S_T=\operatorname{ps}(X_T)\) by the rooted recurrence \(B_T(z)=z\prod_U(S_U-B_U(z))\), \(S_T=L(B_T)\), where \(L(z^j)=(1-q^j)^{-1}\) sums over every possible root color. The table gives exact residues modulo \(998244353\); all denominators were invertible. Here \(\Delta\) is the product of squared even–odd differences over the 945 inventories.

| \(q\) | Distinct order-169 values | \(\Delta\) | Order-297 \(S_{\rm even}-S_{\rm odd}\) |
|---:|---:|---:|---:|
| 3 | 1,890 | 555401036 | 540478675 |
| 243 | 1,890 | 449713787 | 361411478 |

The order-169 trades separate early in the coloring series. Measured from the first weight occupied on either side, the first unequal coefficient occurred at offsets \(0,1,2,3,4,5\) for **120, 402, 240, 128, 51, 4** inventories, respectively.

For the order-297 pair, bit 0 roots each joined-path limb at the end of the first \(P_s\); bit 1 roots it at the second vertex of the other \(P_s\), for \(s=3,4,5,6\). The two series start at weight 140 and agree through 141, but their exact \(q^{142}\) coefficients are **32,870,341 even versus 32,887,141 odd**. In the edge inclusion–exclusion calculation at \(q=3\), the differences for zero through seven omitted internal limb edges all vanished; the eight-cut difference was \(707658234\) modulo \(998244353\). The cut matching delays a discrepancy, but the higher layers do not cancel it.
