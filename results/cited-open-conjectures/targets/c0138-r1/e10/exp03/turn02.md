REPORT:

No counterexample in the specified band. For \(5001\le k\le15000\), certified 640-bit root intervals determined all **4,639,861** auxiliary convergents with \(2\le Y\le10^{80}\). There were 349 simultaneous-power hits across the tested \((t,m)\) pairs; 256 passed coprimality. All 256 had \(M^2<P^3\), with no ties.

| Auxiliary degree \(t\) | Convergents | Simultaneous powers by \(m\) | Coprime hits by \(m\) |
|---:|---:|---|---|
| 3 | 1,545,377 | \(m=2:\ 187\) | \(m=2:\ 126\) |
| 4 | 1,546,149 | \(m=2:\ 58;\ m=3:\ 2\) | \(m=2:\ 45;\ m=3:\ 2\) |
| 6 | 1,548,335 | \(m=2:\ 78;\ m=3:\ 24\) | \(m=2:\ 64;\ m=3:\ 19\) |

The largest tested \(M^2/P^3\) came from \(p/q=17/4,\ k=5893,\ s=6\). Exactly, \(17^6-5893\cdot4^6=-159\), so \(M=24{,}137{,}569\), \(P=159\cdot17\cdot5893\cdot4=63{,}715{,}116\), and
\[
\frac{M^2}{P^3}=\frac{118587876497}{52647853611779635392}<1.
\]
For \(t=6\), no convergent had numerator and denominator both exact \(m\)th powers for any \(m\ge4\).

**This route is exhausted in the tested window, without a defect cutoff.** At every tested \((t,m)\), \(s=tm\ge6m-6\), so a win would force \(p^m/q^m\) to be an auxiliary convergent by Legendre’s criterion. An integer auxiliary root cannot qualify either: its distance from the reduced \(X/Y\) is at least \(1/Y\) for \(Y\ge2\). Thus the null result excludes original-definition witnesses in this radicand band for \(s=6,8\) through \(q=10^{40}\), and for every \(s=6m\), \(m\ge2\), with \(q^m\le10^{80}\). It does not settle the unrestricted conjecture.
