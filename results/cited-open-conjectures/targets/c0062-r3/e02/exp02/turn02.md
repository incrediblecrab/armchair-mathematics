REPORT:

**No counterexample occurs in the upper 25 degrees.** For every dominance pair \(\mu\le\lambda\) of sizes 10–12 and every \(k\ge25\), all coefficients at \(t^{U-h}\), \(0\le h\le24\), are strictly positive, where \(U=k\,n(\lambda')+n(\mu)\). Every coefficient at \(t^U\) is exactly 1.

| Size | Dominance pairs | Coefficients tested | Range at \(h=1\) | Range at \(h=24\) |
|---:|---:|---:|---:|---:|
| 10 | 818 | 20,450 | 6–9 | 2,880–10,518,300 |
| 11 | 1,426 | 35,650 | 7–10 | 14,400–38,567,100 |
| 12 | 2,618 | 65,450 | 8–11 | 86,399–131,128,140 |

I computed \(E_{\lambda\mu}(t)=[P_\mu(t)]e_{\lambda'}\) by the paper’s vertical-strip Pieri rule (6.5)–(6.6). Since \(E(t)=E(0)K(t)\), triangular substitution gives the reversed coefficients through \(h=24\) as the coefficients of
\[
\frac{L_\lambda}{(1-t)^{|\lambda|}}\,
t^{n(\mu)-n(\lambda)}
\bigl(E(t)^{-1}E(t^{-1})\bigr)_{\lambda\mu}
\pmod{t^{25}}.
\]
This covers **every** \(k\ge25\), not just \(k=25\): replacing \(J_\lambda(t^k,t)\) by \(J_\lambda(0,t)\) changes each normalized Schur coordinate by \(O(t^k)\). In the reversed coordinate its multiplier is \(t^{n(\mu)-n(\lambda)}K_{\nu\mu}(t^{-1})\), whose lowest exponent is \(n(\nu)-n(\lambda)\ge0\) for \(\mu\le\nu\le\lambda\). Thus reversal loses no precision.

For example, for \(\lambda=(5,4,3)\), \(\mu=(3,3,2,2,2)\), the coefficient at \(t^{U-24}=t^{19k-3}\) is exactly **11,367,682** for every \(k\ge25\). All single-row results also agreed with (5.1). The 121,550 positive coefficients rule out this band as a source of counterexamples in these sizes; they support Conjecture 1.5 without settling it.
