REPORT:

The oversmoothing hypothesis is ruled out for all 45 even sizes \(10\le n\le98\). With \(\beta=n2^{-n}\binom{n}{n/2}\) and \(\ell=k+r\), the exact result is
\[
\sum_{j=0}^k 2^{-k}\binom{k}{j}f_{\tau(r)}(2j-k+r)
\begin{cases}
<\beta,&\beta^2\le\ell<n-1,\\
=\beta,&n-1\le\ell\le n.
\end{cases}
\]
There is no fixed-\(\tau\) failure and no candidate RAC counterexample from this test.

All **920 intervals** were certified without bisection or root isolation. On each interval clipped to \(\ell\ge\beta^2\), the test used the midpoint tangent to \(\tau\), except on the final interval, where it used the tangent at \(\ell=n\). All 1,840 endpoint comparisons were exact in \(\mathbb Q(\sqrt n)\): 830 intervals had two strict endpoints, 45 had one strict endpoint, and the 45 final intervals had two equalities. The tangent expectation is convex and bounds the original expectation above, so these checks cover every interior point, independently of any reported atom crossings.

Equality on the final interval is genuine: there \(k=n-1\), and the tangent satisfies \(T(r)=(1-r)(\beta+\sqrt n)/\beta^2\le 1-r=\min_j|2j-k+r|\). Thus no atom is smoothed, and the absolute-value expectation is exactly \(\beta\) throughout, including at \(\ell=n\).
