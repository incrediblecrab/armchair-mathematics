REPORT:

**No counterexample: zero rooted halves survived the radius cutoff, so there were zero reciprocal matches in all 48 \((n,m)\) cells.** This rules out the proposed mechanism for \(27\le n\le32\), half orders 13–16, and \(5\le m\le12\). It does not settle the conjecture at any of these orders.

The enumeration covered all 1,301, 3,159, 7,741, and 19,320 unrooted half-trees of orders 13, 14, 15, and 16, respectively, with every inequivalent root considered when the unrooted radius screen passed. For \(D=2^{46}\), exact root isolation gave the following strict same-order comet bounds:
\[
u_n-2<D\,g(C(k,n-2k))<u_n.
\]

| \(n\) | \(k\) | \(u_n\) | Eligible rooted halves | Reciprocal matches |
|---:|---:|---:|---:|---:|
| 27 | 5 | 1,509,949,472 | 0 | 0 |
| 28 | 6 | 691,752,905 | 0 | 0 |
| 29 | 6 | 309,361,304 | 0 | 0 |
| 30 | 6 | 138,350,581 | 0 | 0 |
| 31 | 6 | 61,872,262 | 0 | 0 |
| 32 | 6 | 27,670,118 | 0 | 0 |

The cutoff is necessary: if a join has \(\lambda_2=\sqrt m\) and beats the displayed comet, each half is a proper subtree, so \(\rho(H)-\sqrt m<g(T)<u_n/D\). Forest matching polynomials gave the comparisons exactly. Once \(\rho(H-a)<\sqrt m\), interlacing puts every non-Perron eigenvalue of \(H\) below \(\sqrt m\); testing the characteristic polynomial at \(\sqrt m\) and \(\sqrt m+u_n/D\) therefore decides the strict radius window without rounding.

The order-29 control confirms that **reciprocity works; competitiveness fails**. Joining the centers of stars with 12 and 15 leaves gives responses \(-1/5\) and \(-1/2\) at \(\sqrt{10}\), with \(10(-1/5)(-1/2)=1\). Its characteristic polynomial is \(x^{25}(x^2-10)(x^2-18)\), so its gap is exactly \(\sqrt{18}-\sqrt{10}>1\). In the tested range the hypothesis fails before response matching is needed.
