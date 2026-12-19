REPORT: No counterexample for the specified quintic split. Across all \(q=rt>3000\) with \(r\le64\), prime \(t\le10^6\), \(t\equiv1\pmod5\), and \(\gcd(r,t)=1\), the four nontrivial roots modulo \(t^5\) gave **159,217,265** positive integral reconstructions. Of these, **113,747,927** satisfied \(\gcd(p,kq)=1\). None met both necessary conditions \(p<q^2\) and \(|w|<q\).

| Range | Integral | Primitive | Maximizer \((r,t,p,w)\) | Exact maximum \(R=\min(p^5,kq^5)^2/P^3\) |
|---|---:|---:|---|---|
| Full search | 159,217,265 | 113,747,927 | \((9,571,11383316885083,4)\) | \(\displaystyle\frac{5139^{12}}{4^{15}p^3(p^5-1024)}<10^{-68}\) |
| \(t>3000\) | 158,768,444 | 113,427,681 | \((3,3271,13465018011056516,-1)\) | \(\displaystyle\frac{9813^{12}p^7}{(p^5+1)^3}<10^{-81}\) |

In each row, \(q=rt\), \(k=(p^5-w^5)/q^5\), and \(P=|w|^5pkq\). Both maxima are attained by genuine surd convergents: \(k\) is not a fifth power, and \(2q|w|^5<p^4\) certifies \(\lvert p/q-k^{1/5}\rvert<1/(2q^2)\).

The maximum fell further, below \(10^{-104}\) for \(100000<t\le300000\) and below \(10^{-120}\) for \(300000<t\le10^6\). This factor assignment is exhausted in the stated range; the result does not establish the conjecture for other assignments or denominators.
