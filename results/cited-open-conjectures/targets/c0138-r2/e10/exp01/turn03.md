REPORT:

**No counterexample exists in this quartic family.** For every odd \(r\ge3\), with \(k=(r^4-1)/16\), every admissible convergent of \(k^{1/4}\) satisfies the stronger inequality
\[
\max(p^4,kq^4)^2<P^3,\qquad P=|p^4-kq^4|\,pkq.
\]
This excludes **both** numerator conventions, with no denominator or height cap. It does not settle the conjecture outside this family.

A later convergent **can beat the seed** without reaching \(3/2\). At \(r=9,\ k=410\), the seed \(9/2\) has \(C=6561<P=7380\), so both gains are below \(1\). The later convergent \([4;2,1457,2,2,2]=157449/34990\) has \(d=170035201\) and
\[
P=384066603721587929100
< M=614553401292604100000.
\]
Both later gains therefore exceed \(1\).

**All-denominator certificate.** Write \(B=r^4,\ \alpha=k^{1/4},\ C=\max(p^4,kq^4),\ D=|p^4-kq^4|\), and \(m=\min(p,q\alpha)\). Suppose even the larger-numerator test gives \(C^2\ge P^3\). Then
\[
D\le\frac{C^{2/3}}{pkq},\qquad \frac DC<\frac15,\qquad m^4>\frac45 C\ge\frac45kq^4.
\]
Factoring the difference of fourth powers and using \(p\ge m\) gives
\[
4kq\,|q\alpha-p|
\le\frac{C^{2/3}}{p m^3}
<\frac{(5/4)^{2/3}}{m^{4/3}}
<\frac{5/4}{k^{1/3}q^{4/3}}.
\]
Since \(k\ge5>(5/4)^3\), any hit requires \(\epsilon=|q\alpha-p|<1/(4kq^{7/3})\).

For the Padé bound put \(a=1/4,\ z=1/B\), and define
\[
F_{n,t}(z)=\sum_{j=0}^n(-1)^j\binom{2n-j}{n}\binom{n+t}{j}z^j,\qquad
H_n=F_{n,a},\quad Q_n=F_{n,-a}.
\]
Vandermonde's identity gives \(Q_n=\sum_{i=0}^n\binom{n-a}{i}\binom{n+a}{n-i}(1-z)^i\). Multiplying by \((1-z)^a\) and applying Vandermonde again gives the exact coefficient
\[
[z^j]\bigl(Q_n(1-z)^a\bigr)=(-1)^j\binom{n+a}{j}\binom{2n-j}{n}.
\]
Thus the residual after subtracting \(H_n\) starts at degree \(2n+1\), with coefficient
\[
\ell_n=(-1)^n\binom{n-a}{2n+1}
=-\frac{a\prod_{i=1}^n(i^2-a^2)}{(2n+1)!}.
\]
Here \(|\ell_0|=1/4\) and \(|\ell_{n+1}/\ell_n|<1/4\). Starting at degree \(2n+1+t\), the successive coefficient ratio is
\[
\frac{(n+1+t)(n+1-a+t)}{(t+1)(2n+2+t)}\le\frac{n+1+t}{t+1}.
\]
Summing the majorant proves the proposed bound
\[
|Q_n(1-z)^a-H_n|\le\frac{z^{2n+1}}{4\cdot4^n(1-z)^{n+1}}.
\]
By degree and leading coefficient,
\(H_{n+1}Q_n-Q_{n+1}H_n=\binom{2n+2}{n+1}\ell_n z^{2n+1}\ne0\).

Set \(u_n=r(8B)^nH_n,\ v_n=2(8B)^nQ_n\). These are integers: in \(\binom{n\pm1/4}{j}\) the odd part of \(j!\) cancels against the numerator progression of step \(4\), and the remaining denominator divides \(8^j\). Using \(|Q_n|\le4^n(1+z)^n\) and the residual bound gives
\[
|v_n|\le2A^n,\qquad |v_n\alpha-u_n|\le LE^{-n},\qquad
A=32(B+1),\quad E=(B-1)/2,\quad L=\frac r{4(B-1)}.
\]

The seed \(r/2\) has \(d=1\) and \(C^2/P^3=512/[r^7(1-r^{-4})^3]\), decreasing from \(243/1000\). Off the seed, if \(2qL\le1\), then \(1\le|2p-rq|\le2\epsilon+qL<1\), a contradiction. Otherwise take the least \(n\) with \(E^n\ge2qL\). The adjacent determinant ensures \(v_jp-u_jq\ne0\) for \(j=n\) or \(n+1\). Consequently \(1\le2A^{n+1}\epsilon+1/2\), so whenever \(A\le E^h\),
\[
kq^{7/3}<A^{n+1}<A^2(2qL)^h.
\]

For \(r\ge5\), \(E^2/A=(B-1)^2/[128(B+1)]>1\) and increases with \(B\). Taking \(h=7/3\), a hit therefore requires \(A^6(2L)^7/k^3>1\). But
\[
\frac{A^6(2L)^7}{k^3}
=\frac{2^{35}}{r^9}\frac{(1+r^{-4})^6}{(1-r^{-4})^{10}}
\]
decreases with \(r\); at \(r=15\) it is already less than \(895/1000\). **This eliminates every odd \(r\ge15\).**

**Finite remainder.** At \(r=3\), the decisive integer comparison is
\[
2624^6=326424677882974437376<671088640000000000000=40^{13}.
\]
Taking \(h=13/6\) gives \(q<A^{12}(2L)^{13}/k^6\). For \(5\le r\le13\), taking \(h=2\) gives \(q<A^6(2L)^6/k^3\). The exact enumeration was:

| \(r\) | \(k\) | Largest \(q\) allowed by cutoff | First convergent \(q\) beyond cutoff | Admissible checked | Largest \(M^2/P^3\) checked |
|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 241414015177577 | 251265057951258 | 20 | \(32/135\) |
| 5 | 39 | 4504893 | 7989202 | 7 | \(32/4875\) |
| 7 | 150 | 587766 | 5255311 | 3 | \(16/25725\) |
| 9 | 410 | 129603 | 91793349 | 5 | \(16/149445\) |
| 11 | 915 | 38830 | 234250 | 2 | \(32/1217865\) |
| 13 | 1785 | 14244 | 17576 | 1 | \(32/3921645\) |

The enumeration used common continued-fraction prefixes of \(b/T\) and \((b+1)/T\), where \(b=\lfloor\sqrt[4]{kT^4}\rfloor\) was computed by two integer square roots. Precision was increased until the common prefix included the first denominator beyond the cutoff. All 38 admissible entries passed the strict integer check \(M^2\le C^2<P^3\); in each finite row the seed maximized both squared ratios.
