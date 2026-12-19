REPORT:

**No counterexample in the specified edge-center sector.** At orders 29 and 30, respectively, 50 and 15 half-tree pairs passed the radius test. **No port pair passed the Perron-weight test.** This excludes the sector for both splits, not other centers or splits at those orders.

| Split | Eligible distinct-radius pairs | Pairs with \(\lvert r_1-r_2\rvert<U_n\) | Port-class pairs tested | Actual port pairs represented | Weight-test survivors |
|---|---:|---:|---:|---:|---:|
| 14+15 | 7,672,546 | 50 | 6,645 | 10,500 | 0 |
| 15+15 | 9,498,091 | 15 | 2,186 | 3,375 | 0 |

**Exact certificate.** Set \(Q=2^{48}\). Isolating the top two roots of every legal comet’s matching polynomial gave the unique best comet parameter \(k=6\) at both orders:
\[
1{,}237{,}445{,}211 < Qg(C(6,17)) < 1{,}237{,}445{,}213,\qquad
553{,}402{,}322 < Qg(C(6,18)) < 553{,}402{,}324.
\]
Use the respective upper endpoints divided by \(Q\) as \(U_n\). The census covered all 3,159 unrooted halves of order 14 and all 7,741 of order 15. Integer sign-variation counts certified the Perron-root intervals; polynomial gcds certified equality for roots sharing an interval.

For each remaining port class, I bounded the **squared** coordinate \(\alpha_u^2=\chi_{H-u}(r)/\chi'_H(r)\) by rational interval arithmetic. With \(W=2^{72}\), the resulting bounds on the **unsquared** product used by Lemma 6.2 were
\[
\begin{aligned}
n=29:\quad W\min_{u,v}\alpha_u\alpha_v
&\ge 990{,}119{,}435{,}910{,}989{,}014 > 47\,W U_{29},\\
n=30:\quad W\min_{u,v}\alpha_u\alpha_v
&\ge 798{,}166{,}626{,}499{,}371{,}832 > 85\,W U_{30}.
\end{aligned}
\]
Thus even the weakest port coupling among radius-compatible pairs forces the edge-center gap above the comet bound. No joined polynomial needed root isolation.
