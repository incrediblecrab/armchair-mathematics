REPORT:

**The gap hypothesis is certified for both shapes.** All 35,622 mixed forward differences were nonnegative, and exact polynomial division found no negative coefficient for small \(k\). Together with the previously certified bands, this proves Haglund’s Schur-positivity statement for \(\mu=(3,3,2)\) and \((4,3,2)\) for every \(k\ge1\). Neither shape is a counterexample; the general conjecture remains unresolved.

| \(\mu\) | Range of \(j\) | Gap polynomials | Identically zero | Zero differences | Positive differences | Negative differences |
|---|---:|---:|---:|---:|---:|---:|
| \((3,3,2)\) | \(0\)–\(15\) | 352 | 202 | 7,860 | 4,812 | 0 |
| \((4,3,2)\) | \(0\)–\(16\) | 510 | 238 | 11,959 | 10,991 | 0 |

For the certificate, I computed \(b_{ih}=[q^it^hs_\lambda]J_\mu\) from the filling formula (2.3) and the substitution \(p_m\mapsto(1-t^m)p_m\) in (2.4). Write \(n=|\mu|\), take \(U=7,10\) respectively, and set \(r=U+1+a,\ k=r+1+b\). At degree \(jk+r\), the normalized coefficient is exactly
\[
P_{\lambda,j}(a,b)=\sum_{h\le j}\sum_{i=0}^{U}b_{ih}
\binom{n-1+(j-h)k+r-i}{n-1}.
\]
This polynomial has total degree at most \(n-1\). The table counts every \(\Delta_a^u\Delta_b^vP_{\lambda,j}(0,0)\) with \(u+v\le n-1\); these are its coefficients in the basis \(\binom au\binom bv\). Their signs therefore certify **every** integer \(a,b\ge0\), not just the evaluation nodes. The quotient is polynomial: all numerator Taylor coefficients of total order below \(n\) at \((q,t)=(1,1)\) vanished exactly. Its degree is at most \(U+k\deg_t J_\mu-n\), so no higher \(j\) is needed.

For \(1\le k\le U\), all **454** Schur numerators divided exactly by \((1-q)^n\), with nonnegative quotient coefficients. For \((3,3,2)\), the number of nonzero Schur polynomials was 1 at \(k=1\), 6 at \(k=2\), and 10 throughout \(3\le k\le7\). For \((4,3,2)\), it was 1, 12, and 16 at \(k=1,2,3\), then 17 throughout \(4\le k\le10\).
