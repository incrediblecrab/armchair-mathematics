REPORT:

**No counterexample.** I certified squarefree targets \(t=20n+2\) with \(n\equiv1\pmod{21}\) whose least successful \(|w|=|y-z|\) is exactly **21** and **63**. In each case the exact slice counts are
\[
r_2(t-25w^2)=
\begin{cases}
0 & 0\le w<K,\\
8 & w=K.
\end{cases}
\]
I also checked \(P(x,y,z)=n\) directly at the successful slice. The \(K=63\) example has a 1,102-digit \(n\).

**Reproducible certificates.** Take \(q_0,\ldots,q_{K-1}\) to be the first \(K\) primes congruent to \(3\bmod4\) above \(5K\), in increasing order. Put \(c=25K^2,\ D=2q_0,\ F=2^a,\ G=13^b\).

| \(K\) | \(q_0\) | \(q_{K-1}\) | \(a\) | \(b\) | \(j\) |
|---:|---:|---:|---:|---:|---:|
| 21 | 107 | 331 | 361 | 98 | 15970 |
| 63 | 331 | 1151 | 1225 | 332 | 259528 |

Let \(M=105FG\prod_w q_w^2\). Take the least nonnegative CRT solution \(A\) with residues \(2,1,1,D-c\) modulo \(5,21,F,G\), respectively, and \(A\equiv25w^2-c+q_w\pmod{q_w^2}\) for each \(w<K\). The explicit targets are \(\ell=A+jM,\ t=\ell+c,\ n=(t-2)/20\).

For every earlier slice, \(t-25w^2\equiv q_w\pmod{q_w^2}\), so the two-square theorem rules it out. At \(K\), the difference is the prime \(\ell\equiv1\pmod4\), giving exactly eight signed ordered representations. In both examples \(t=2q_0p\) with \(p=(\ell+c)/D\) a third distinct prime, certifying squarefreeness.

The primality checks were exact. I verified \(5^{(\ell-1)/2}\equiv-1\pmod\ell\); for \(h=2^{(p-1)/13}\bmod p\), I verified \(h^{13}\equiv1\pmod p\) and \(\gcd(h-1,p)=1\). These order tests force every prime divisor of \(N\) to be \(1\bmod H\) for \((N,H)=(\ell,F),(p,G)\). In each case \(H^3>4N\), so a composite \(N\) would have exactly two factors \(1+iH,1+j'H\), with \(i+j'<H\). Writing \((d,s)=\operatorname{divmod}((N-1)/H,H)\), I checked that \(s^2-4d\) was not a nonnegative square, excluding that factorization.

**The delay is unbounded, not just observed twice.** For any fixed \(K=21(2k+1)\), use the proposed prime progression modulo \(M_0=420\prod_wq_w^2\), without requiring \(t/D\) to be prime. No prime dividing \(M_0\) forces a square in \(t\): \(2\) and \(q_0\) occur exactly once, and the other modulus primes do not divide \(t\). Among primes \(\ell\) in the progression, the relative density with \(\ell+c\) squarefree is
\[
\prod_{\substack{s\ {\rm prime}\\s\nmid M_0c}}
\left(1-\frac1{s(s-1)}\right)>0.
\]
Indeed, each such \(s\) excludes one unit class modulo \(s^2\). The prime number theorem in fixed progressions gives each finite product; for \(\ell\le X\), Brun–Titchmarsh bounds the omitted range \(Y<s\le X^{1/4}\) by \(O_K(X/(Y\log X))\), and counting integers bounds the larger-square tail by \(O_K(X^{3/4})\).

Thus the hypothesis succeeds: **no fixed prefix of \(w\)-slices suffices to find a representation for every represented target in this branch.** It does not disprove Sun’s conjecture: every constructed target has a witness at the prescribed next slice.
