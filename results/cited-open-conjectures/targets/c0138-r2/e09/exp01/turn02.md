REPORT:

The degree-cutoff hypothesis holds. Every witness to \(M^2>P^3\) must satisfy
\[
\boxed{s+3<\frac{1610091}{50}\max\{1,\log k\}.}
\]
The coefficient is exactly \(32201.82\), improving the proposed \(100000\). For \(k=2\), this gives \(s\le32198\). No counterexample was found; the gain conjecture remains undecided below the cutoff.

**Upper bound from a hit.** Write \(D=|p^s-kq^s|\). A hit requires \(q\ge2\), since for \(q=1\) we have \(M\le k\le P\). It also requires \(p>q\), since otherwise \(kq^s\ge2p^s\) and \(M\le D\le P\). Now \(M^2>(Dpkq)^3\) gives \(D<M^{2/3}/(pkq)<M\), so \(p^s\le M+D<2M\). Consequently, for either defect sign,
\[
0<|\Lambda|:=|s\log(p/q)-\log k|
=\log(1+D/M)<\frac1{pkqM^{1/3}}
<\frac{2^{1/3}}{kq}\,p^{-(s+3)/3}<p^{-(s+3)/3}.
\]

**Two-logarithm bound.** Laurent–Mignotte–Nesterenko, *Formes linéaires en deux logarithmes et déterminants d’interpolation* (1995), Corollary 2, gives in degree one
\[
\log|\Lambda|\ge-24.34\,L_1L_2\max\{\log b'+0.14,21,1/2\}^2,
\qquad b'=s/L_2+1/L_1.
\]
It requires positive multiplicatively independent bases and \(L_i\ge\max\{h(\alpha_i),|\log\alpha_i|,1\}\). Both bases \(p/q,k\) exceed one and are independent: no positive power of the reduced noninteger \(p/q\) is an integer. Their heights are \(\log p,\log k\). Thus \(L_1=\log p\) is admissible since \(p\ge3\), and \(L_2=\max\{1,\log k\}\) handles \(k=2\) explicitly. Setting \(X=s/L_2\) gives \(b'<X+1\). Comparing bounds and cancelling \(\log p\) yields
\[
X+3/L_2<73.02\max\{\log(X+1)+0.14,21\}^2.
\]

**Exact tail certificate.** Put \(C=73.02\cdot21^2=1610091/50\). The rational checks
\[
(87/32)^{10}<C+1<(8/3)^{11},\qquad 8/3<e<87/32
\]
give \(10<\log(C+1)<11\). At \(X=C\), the constant branch divided by \(X\) equals \(1\), and the logarithmic branch divided by \(X\) is less than \((11.14/21)^2=310249/1102500<1\). Both ratios decrease on the entire tail \(X\ge C\): for the logarithmic branch the derivative has the sign of \(2X/(X+1)-\log(X+1)-0.14<0\). Thus \(X\ge C\) is impossible. For \(X<C\), the logarithmic term is below \(11.14<21\), so the comparison gives \(X+3/L_2<C\), proving the stated cutoff.
