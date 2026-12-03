REPORT: The negative-slope hypothesis is ruled out for all nine families. The linear coefficient is strictly positive for every integer \(m\ge b+1\), not just at the sampled lengths. This supports the conjecture but does not settle it.

**Exact certificate.** Set \(x=m+a\) and write \((z)_j=z(z+1)\cdots(z+j-1)\). The nine computed slopes reduce to three formulas:
\[
[t]\Omega_m(t)=
\begin{cases}
\dfrac{720(x+8)}{(x+6)_7}, & b=0,\\[5pt]
\dfrac{480(x^2+28x+153)}{(x+6)_8}, & b=1,\\[5pt]
\dfrac{480(x^3+39x^2+527x+2142)}{(x+6)_9}, & b=2.
\end{cases}
\]
Every numerator and denominator is positive on the legal range. Increasing \(a\) has exactly the same effect on the slope as increasing \(m\). All three slopes approach zero from above at order \(m^{-6}\).

**Why the computation covers every \(m\).** With \(h=m+3\) and \(r=13+a+b\), I counted fillings by iterating the sublevel-diagram recurrence \(V_0(\nu)=\mathbf1_{\nu=\mu}\), \(V_k(\nu)=\sum_{\mu\subseteq\eta\subseteq\nu}V_{k-1}(\eta)\) over strict diagrams. Thus \(V_k(\lambda)=\Omega_m(k)\). Interpolating the degree-at-most-\(r\) quotient \(Q_m(t)=\Omega_m(t)/\binom{t+h-1}{h}\) gives
\[
N(m):=(h+1)_r\,h[t]\Omega_m(t)
=\sum_{k=1}^{r+1}(-1)^{k-1}\binom{r+1}{k}
(k-1)!(h+k)_{r+1-k}\,\Omega_m(k).
\]
For fixed endpoint entries \(u\le v\) at columns \(6+b\) and \(m+6\) of row 3, the intervening cells contribute \(\binom{m-b-1+v-u}{v-u}\); the rest of the count is independent of \(m\). Hence \(\deg_m\Omega_m(k)\le k-1\), so every summand for \(N\) has degree at most \(r\). The \(r+1\) exact values at \(m=b+1,\ldots,b+r+1\) therefore determine each displayed formula identically.

As a check, direct finite differences of the **unfactored** order polynomial agreed at all nine initial parameters. For \((a,b,m)=(0,0,1)\), the shape is \((10,8,6,3,2,1)/(6,5,2)\), its first three filling counts are \(1,308,20940\), and its slope is \(3/4004\).
