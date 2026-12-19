REPORT:
**No counterexample.** For both \(\mu=(5,4,2,1)\) and \(\mu=(5,3,2,1,1)\), every Schur coefficient that vanished at \(q=1\) also vanished identically in \(q\). The proposed cancellation test is therefore exhausted for these two shapes, for every integer \(h\ge1\).

| \(\mu\) | Dominated targets | Positive at \(q=1\), \(h=1\) | Identically zero among dominated targets, \(h=1\) | Positive at \(q=1\), every \(h\ge2\) |
|---|---:|---:|---:|---:|
| \((5,4,2,1)\) | 43 | 26 | 17 | 43 |
| \((5,3,2,1,1)\) | 35 | 26 | 9 | 35 |

For the all-\(h\) screen, I computed \(L_\lambda(h)=[s_\lambda]F_{\mu,h}(1)\) from the Gram form (2.1) and cell product (1.1) at \(h=-1,\ldots,-13\), interpolated in degree at most 12, and checked at \(h=-14\). On each dominance ideal, the values were strictly positive for \(2\le h\le8\). Every forward difference of orders 1 through 12 at \(h=8\) was also positive, so the Newton expansion proves strict positivity for every integer \(h\ge8\). Targets outside the ideals vanish by triangularity.

For \(1\le h\le8\), I also checked **every coefficient in \(q\)**. I reconstructed \([s_\lambda]J_\mu(q,t)\) by exact modular interpolation and CRT, with modulus \(998244368971909710889394239>2\cdot12!\,24^{12}\), using the coefficient bound from (2.5). After setting \(t=q^{-h}\), applying the shift, and dividing exactly by \((q-1)^{12}\), there were **60,502 positive coefficients and none negative**. As a checkpoint, both shapes at \(h=1\) gave \([s_{(4,3,2,2,1)}]F_{\mu,1}=q^{11}(1+q)^6\). This supports Wilson’s conjecture but does not settle it.
