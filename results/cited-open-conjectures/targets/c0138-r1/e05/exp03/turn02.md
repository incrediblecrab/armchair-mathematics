REPORT:
No counterexample occurs in the specified box. Across 1,004 eligible \((p,q,h)\), the exact Farey search tested **6,087 exponent convergents**: 1,288 for \(h=2\), 1,495 for \(h=3\), 1,663 for \(h=5\), and 1,641 for \(h=7\). Every one had \(M^2-P^3<0\).

The largest tested \(M^2/P^3\) occurred at \(p/q=3/2,\ h=2,\ n=7,\ s=12\). Here \(k=128\), \(d=3^{12}-128\cdot2^{12}=7{,}153\), \(M=524{,}288\), and \(P=7{,}153\cdot3\cdot128\cdot2=5{,}493{,}504\). Thus
\[
\frac{M^2}{P^3}=\frac{16{,}384}{9{,}881{,}626{,}605{,}579}<1.
\]
Higher degrees did worse: every tested ratio with \(s\ge32\) was below \(2^{-98}\), and every one with \(s\ge8192\) was below \(2^{-28056}\).

The exclusion covers **every reduced exponent pair** in the stated box, not just those enumerated. A win would force
\[
\left|\frac{\log(p/q)}{\log h}-\frac ns\right|
=\frac{\log(1+|d|/M)}{s\log h}
<\frac{1}{s\log h\,M^{1/3}pkq}<\frac1{2s^2},
\]
since \(M^{1/3}\ge2^{s/3}\ge s\) for \(s\ge12\). Legendre’s criterion would therefore put \(n/s\) among the tested convergents. This rules out the hypothesis in the finite box; it does not establish the conjecture outside it.
