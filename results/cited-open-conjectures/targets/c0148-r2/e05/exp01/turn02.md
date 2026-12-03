REPORT:

**No counterexample.** The edge/interior hypothesis gives eventual Schur positivity for every fixed \(\mu\), with an effective threshold depending on \(\mu\). For \(\mu=(4,3,2)\), exact chamber coefficients give the stronger result: **Wilson’s specialization is Schur positive for every \(h=-k\ge1\)**. This does not settle all \(h\) for arbitrary \(\mu\).

**Why the profile works.** Write \(L_c=\operatorname{leg}(c)+1\), \(P(u)=\prod_c(1-u^{L_c})=\sum_b p_bu^b\), and \(m_\lambda=[s_\lambda]\prod_j e_{\mu'_j}\). At \(q=1\), the inversion weight in (2.3) disappears and the major index is additive over columns, so \(\widetilde H_\mu\) factors into its single-column functions. Applying (1.4) and using \(P_{(1^\ell)}=e_\ell\) in (1.1) gives exactly
\[
M_\lambda(1,u)=m_\lambda P(u).
\]
By Pieri, \(m_\lambda=K_{\lambda',\mu'}>0\) precisely for \(\lambda\le\mu\); other targets vanish identically by triangularity.

Put \(r=n-1\), write \(M_\lambda=\sum_{a,b}M_{ab}q^au^b\), and let \(c_\lambda(h,d)=[q^d]f_\lambda\). For \(n\ge2\), the exact formula and its leading profile are
\[
c_\lambda(h,d)=\sum_{a+bh\le d}M_{ab}\binom{d-a-bh+r}{r},\qquad
B_\lambda(x)=\frac{m_\lambda}{r!}\sum_b p_b(x-b)_+^r.
\]
There is an **effective error bound, including at the knots**. Take \(L=A+r+1\). For \(0\le d\le D=hS+A-n\),
\[
\left|r!\left(c_\lambda(h,d)-h^rB_\lambda(d/h)\right)\right|
\le rL(S+A+L)^{r-1}\|M_\lambda\|_1\,h^{r-1}.
\]
Indeed, set \(x=d-bh\). For \(x\ge a\), compare \(\prod_{j=1}^r(x-a+j)\) to \(x^r\) one factor at a time; each factor changes by at most \(L\). For \(0\le x<a\), the omitted \(x^r\) is at most \(L(x+L)^{r-1}\); for \(x<0\), both terms vanish. No distance from a knot is required.

The profile divided by \(m_\lambda\) is the convolution of the indicators of \([0,L_c]\). It is symmetric and unimodal, and its value at \(1\) is \(1/r!\), so \(r!B_\lambda(x)\ge m_\lambda\) on \([1,S-1]\). For sufficiently large \(h\), this covers \(h\le d\le D/2\), and the displayed error is then dominated by the leading term. For \(d<h\), only \(b=0\) contributes: (1.4) gives \(M_\lambda(q,0)=[s_{\lambda'}]\widetilde H_\mu(X;q,0)\), nonnegative by Haiman, and division by \((1-q)^n\) preserves nonnegativity there. Reciprocity covers the opposite edge. The case \(n=1\) is just \([h]_q\).

Polynomiality need not be assumed in this argument: along \(t=q^v\) for any positive integer \(v\), the limiting Gram form (2.1) is positive definite, so \(P_\mu\) is regular at \(q=1\) and (1.1) vanishes to order at least \(n\). Each coefficient of \(z^j\) in \(M_\lambda(e^z,e^{-vz})\) is polynomial in \(v\). For \(j<n\) it therefore vanishes also at \(v=-h\), giving the required divisibility by \((1-q)^n\).

**Exact test for \((4,3,2)\).** I computed \(M_\lambda\) from all \(9!\) standardized fillings in (2.3), applying \(p_i\mapsto(u^i-1)p_i\) and the sign \((-1)^9\). The factorization and edge identity held for all 30 targets; 17 were dominated and the other 13 vanished. Here \(P(u)=(1-u)^4(1-u^2)^3(1-u^3)^2\) and \(D=16h+1\).

| Range | Exact certificate |
|---|---|
| \(1\le h\le10\) | Direct division: 13,490 positive coefficients, 1,810 zero, none negative among the 17 targets. |
| \(h\ge11,\ h\le d\le8h\) | Write \(d=vh+s\). For \(s=0,\ldots,10\), all 11,934 Newton coordinates in \(h-11\) were strictly positive. In the gaps \(s=11+i,\ h=12+i+j\), all 5,355 mixed Newton coordinates were strictly positive. |

These are certificates for whole chambers, not extrapolations: the active binomial summands are fixed in each chamber, of total degree at most eight, so differences through order eight exhaust the polynomial. The same coordinates bound the central error by
\[
8!\left|c_\lambda(h,d)-h^8 B_\lambda(d/h)\right|
\le \frac{122470002092532}{19487171}\,m_\lambda h^7
\qquad(h\ge11,\ h\le d\le8h).
\]
That bound alone certifies strict interior positivity from \(h=6{,}284{,}648\); the actual coefficient coordinates certify it already from \(11\).

As a knot check, for \(\lambda=(3,3,2,1)\), \(h=20\), the coefficients at \(d=79,80,81\) were respectively **71,150,875,739; 77,636,148,116; 84,564,245,003**. The signed profile error at \(d=80=4h\) was negative, but the Schur coefficient itself was positive.
