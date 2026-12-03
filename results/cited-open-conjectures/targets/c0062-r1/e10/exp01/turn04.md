REPORT:

**Conjecture 1.5 holds in size 13 for every integer \(k\ge1\).** Vertical-strip Pieri gave nonzero numerators \(B_{\lambda\mu}(q,t)=[P_\mu(t)]J_\lambda(q,t)\) for all 4,338 strict dominance pairs. Outside dominance the coefficients vanish; the 101 diagonal coefficients are products of positive \(t\)-integers. No counterexample was found.

For each strict pair, set \(L=\deg_t B_{\lambda\mu}\). For \(1\le k\le L\), all **180,182** divisions by \((1-t)^{13}\) were exact. The quotients had **71,336,173 positive coefficients**, no internal zeros, and leading coefficient \(1\).

For \(k>L\), write \(B=\sum b_{ij}q^it^j\) and \(d=hk+r\), \(0\le r<k\). The normalized coefficient is
\[
[t^d]A=\sum_{ki+j\le d} b_{ij}\binom{12+d-ki-j}{12}.
\]
For each fixed \(r<L\), this is a polynomial in \(k-L-1\); for \(r\ge L\), it is a polynomial in \((r-L,k-1-r)\). Both have total degree at most 12. Across **5,071,394 chambers**, all **75,921,950 binomial-basis Newton coefficients** were nonnegative. Every fully activated tail polynomial was identically zero. This certifies all remaining \(k,d\), not just the interpolation samples.

One reproducible certificate is \(\lambda=(5,4,3,1)\), \(\mu=(4,3,2,2,1,1)\), where \(L=35\). For every \(k\ge36\),
\[
[t^{6k}]A=\sum_{j=0}^{6}v_j\binom{k-36}{j},\qquad
v=(23230190881,3931581768,538765444,57429961,4467395,225568,5548).
\]
At \(k=1009\) this gives exactly \(8{,}235{,}708{,}521{,}114{,}511{,}376\). Together with the supplied results through size 12, the all-\(k\) certificate now extends through size 13; it does not settle the conjecture in larger sizes.
