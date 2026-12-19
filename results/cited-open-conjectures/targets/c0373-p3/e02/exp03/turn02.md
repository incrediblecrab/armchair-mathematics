REPORT:
**The far-left family is excluded as a source of first failure.** For every integer \(m\ge3\), the entry at \(k=m\) cannot be negative in the first iterate of \(P_{m^6}\) that has a negative entry. This does not certify the other sites in those rows or settle Conjecture 1.2.

Write \(R_m=P_{n,m}^2/(P_{n,m-1}P_{n,m+1})\), with \(n=m^6\). At the first family member, \((n,k)=(729,3)\), the exact result was
\[
\lfloor R_3\rfloor
=14019183507048991576608263021277387444922610727072291978042247202218276306219.
\]
This is reproducible from Gessel’s determinant: compute \(u_j=(729!)^2[t^{1458}]\det(I_{a-b}(2t))_{a,b=1}^{j}\) for \(j=1,2,3,4\), then divide \((u_3-u_2)^2\) by \((u_2-u_1)(u_4-u_3)\) using integer floor division.

**Uniform certificate.** Set \(q=m^2\), \(M=\binom{q^3+q-1}{q-1}\), and \(B=(q/(q-1))^{q^3}\). The first three binomial terms give \((q/(q-1))^q\ge1+3q/(2(q-1))>5/2\). Also \(2q^3<(5/2)^q\) at \(q=9\), and the inequality persists because \((1+1/q)^3\le(10/9)^3<5/2\). Hence
\[
4M<(2q^3)^q<(5/2)^{q^2}<B.
\]
The word and matrix RSK bounds now give \(P_{n,m}\ge m^{2n}/M-(m-1)^{2n}\ge m^{2n}/(2M)\), since \((m-1)^{2n}\le m^{2n}/B\). The neighbor product is at most \((m^2-1)^{2n}\), so \(R_m\ge(B/(2M))^2>4\). For \(m=3,\ldots,10\), exact integer comparisons certified \(R_m\ge2^{e_m}\) with respective exponents
\[
124,\ 480,\ 1326,\ 2970,\ 5786,\ 10220,\ 16792,\ 26086.
\]

The factor \(4\) explains why no iterate search is needed. If a nonnegative row \(a\) satisfies \(a_m^2\ge4a_{m-1}a_{m+1}\), then \(b=L(a)\) has \(b_m\ge3a_{m-1}a_{m+1}\ge0\). If \(b\) is still nonnegative, then \(b_{m\pm1}\le a_{m\pm1}^2\), so \(b_m^2\ge9b_{m-1}b_{m+1}\). Thus the certificate persists until a failure occurs elsewhere.
