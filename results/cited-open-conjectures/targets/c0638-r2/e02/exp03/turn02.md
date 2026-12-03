REPORT:

**No counterexample occurs on the proposed ray.** Exact computation certified all 60 centers \(n=m^2,\ k=\lceil\sqrt{15}\,m\rceil\) for \(5\le m\le64\). A refinement of the same certificate covers every \(m\ge17\), so there is no untested gap on this ray. This does not settle Chen’s conjecture elsewhere.

For each tested center I computed the three \(u_j\) by integer coefficient extraction and checked \(u_k>T\) and \((u_k-T)^2>u_{k-1}u_{k+1}\) by clearing denominators. The subtraction mattered most at \((n,k)=(100,39)\): even there, the fraction of the positive surrogate minor consumed by \(T\) satisfied
\[
\frac{1307334}{10^{37}}
\le \frac{T(2u_k-T)}{u_k^2-u_{k-1}u_{k+1}}
<\frac{1307335}{10^{37}}.
\]
The smallest certified ratio lower bound occurred at \((4096,248)\), where the **actual** ratio \(R=P_{n,k}^2/(P_{n,k-1}P_{n,k+1})\) satisfies \(1.009672670974634\le R\le1.009672670975\). The scaled curvature \(m\log R\) was between \(0.616076171\) and \(0.616076172\) there, down from \(0.673240020\)–\(0.673240021\) at \(m=16\), consistent with the predicted \(2/\sqrt{11}\).

**Why the certificate never runs out.** Write \(h=k-1\), \(r=n-k\). The key distinction is that the Charlier recurrence only runs through index \(r+1\). Although \(15n>h^2\) on this ray, \(15n\le k^2\), and hence
\[
h^2-15(r+1)=k^2-15n+13k-14>0.
\]
Thus in the recurrence and convolution steps of Lemma 3.8, bounding the index \(j\) by \(r+1\) instead of \(n\) preserves \(t_j\le4/15\) and \(t_j-t_{j-1}\le4/h^2+32/(15h)\). For \(h\ge64\), the calculation of (3.18) therefore still gives \(u_k^2/(u_{k-1}u_{k+1})>k/h\).

For the subtraction step, \(\sum_{j=1}^r 2j/(n-j)^2\le2r/h\), so the exponential factor in the factorial comparison is \(e^{60r/(13h)}\le e^{4k/13}\). When \(d\ge0\), \(d/(k+2)^2<1/15\), so the same comparison applies to \(T\) itself and gives \(T/u_k<(k^2/1500)(4/5)^k<1/(100k)\); when \(d<0\), \(T=0\). Consequently
\[
R>\left(1-\frac1{100k}\right)^2\frac{k}{k-1}
=1+\frac{9800k+1}{10000k(k-1)}>1.
\]
This applies from \(m=17\) onward. The smaller interior centers were checked exactly; \(m=4\) is an endpoint, and \(m<4\) gives \(k>n\).
