REPORT:

**No counterexample occurs in this family.** All 590 labelled choices of \((J,D)\), covered by 30 orbit representatives, give dual Chow polynomials with **six distinct negative real zeros**. The 30 representatives produce just four distinct gamma cubics \(G(t)=g_0+g_1t+g_2t^2+g_3t^3\).

| \(J\) | Example \(D\) | Orbits | Labelled choices | \((g_0,g_1,g_2,g_3)\) | Discriminant |
|---|---|---:|---:|---|---:|
| \(\{10\}\) | \(\{1,5,6,7,8\}\) | 3 | 35 | (1633, 120017, 556549, 163636) | 2523390220304045272333 |
| \(\{10\}\) | \(\{1,5,6,7,11\}\) | 5 | 160 | (1636, 120270, 557843, 164055) | 2545866236760087577492 |
| \(\{5,10\}\) | \(\{1,5,6,7,8\}\) | 6 | 35 | (1657, 122177, 567691, 167122) | 2722528488966936384229 |
| \(\{5,10\}\) | \(\{1,2,6,7,8\}\) | 16 | 360 | (1660, 122430, 568985, 167541) | 2746321258902473281300 |

For each representative, I formed the \(2^{14}\)-entry rank table using the **first extension’s closure** for the second cut: a generator \(U\) lies in \(\operatorname{cl}(X)\) exactly when \(r(X\cup U)=r(X)\). I extracted the flats and solved \(AH^*=Z\) by descending rank, with \(A_{st}=(-1)^d(1+x+\cdots+x^d)\) and \(Z_{st}=(-x)^d\) for rank gap \(d\). In every case \(H^*(0)=-\mu(\hat0,\hat1)\).

**Common root certificate.** Across the four rows, the respective minima of \(g_3,\ G(-1),\ -125G(-1/5),\ G(0)\) are \(163636,\ 274529,\ 175866,\ 1633\). Thus every cubic has one root in each of \((-\infty,-1)\), \((-1,-1/5)\), and \((-1/5,0)\). Since \(H^*(x)=(1+x)^6G(x/(1+x)^2)\), each such root \(t\) gives two distinct negative reciprocal roots via \(x+1/x=1/t-2<-2\). This rules out the proposed extension family, not a counterexample elsewhere to Conjecture 7.3.
