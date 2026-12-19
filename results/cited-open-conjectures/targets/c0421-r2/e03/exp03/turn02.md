REPORT:

**No counterexample: an exact-degree triple cannot cover the nonresidues for any odd prime.** This rules out the proposed hypothesis, not a cover using more rows or a larger degree budget.

The exact search covered all 5,132 odd primes \(p\le 50{,}000\). The first coefficient test retained \(2{,}517{,}479\) triples; the second retained just 108: 33 with all indices even and 75 with one odd index. None had monic product \(Y^n+1\). For example, at \(p=59\), rows \((17,18,24)\) pass both filters, but their monic product has coefficient \(6\) at \(Y^{26}\), where \(Y^{29}+1\) has coefficient zero.

**All-prime obstruction.** Suppose a triple covers. Its monic product must equal \(Y^n+1\): it has degree exactly \(n\) and vanishes at all \(n\) distinct nonresidues. Write \(e\) for the number of odd indices, \(u_i=2r_i-1\), and \(t=2e-5\). The degree sum and the vanishing next-to-leading coefficient give, in \(\mathbb F_p\),
\[
\sum_i u_i=t,\qquad \sum_i u_i^{-1}=t.
\]
Let \(b=\sum_{i<j}u_i u_j\) and \(d=u_1u_2u_3\), so \(b=td\). The cubic with roots \(u_i\) is \(C(T)=T^3-tT^2+bT-d\). If \(e=2\) or \(3\), then \(t=\pm1\) and \(C(t)=(t^2-1)d=0\). This is impossible: every allowed lift satisfies \(3\le u_i\le p-2\).

For \(e=0,1\), the decisive test comes from the same product identity at \(x=1\). Since \(P_r(1)=1\), restoring the leading coefficients gives
\[
\prod_i P_{r_i}(x)=\tfrac12 x^e(x^{p-1}+1).
\]
Put \(L_i=r_i(r_i+1)\). Using \(P'_r(1)=L/2\) and \(P''_r(1)=L(L-2)/8\), the first two derivatives require
\[
\sum_i L_i=2e-1,\qquad \sum_i L_i^2=4(e-1).
\]
Now \(4L_i=u_i^2+4u_i+3\), so the first equation gives \(\sum_i u_i^2=7\). Thus \(b=(t^2-7)/2\) and \(d=b/t\). Newton's identities for \(C\) then give the following exact discrepancies, which must vanish modulo \(p\):

| \(e\) | \(t\) | \(b\) | \(d\) | \(\sum_i L_i^2-4(e-1)\) |
|---:|---:|---:|---:|---:|
| 0 | \(-5\) | \(9\) | \(-9/5\) | \(53/10\) |
| 1 | \(-3\) | \(1\) | \(-1/3\) | \(1/2\) |

No prime \(p<11\) admits an exact-budget triple, so the denominators are harmless. Only \(p=53,\ e=0\) remains. There \(5C(T)=5T^3+25T^2+45T+9\) has root \(T=5\), since its value is \(1484=28\cdot53\). Hence one \(u_i\) must lift to \(5\), giving \(r_i=3\), contrary to all three indices being even. This eliminates the last case.
