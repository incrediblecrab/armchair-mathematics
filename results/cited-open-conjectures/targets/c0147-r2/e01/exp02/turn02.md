REPORT:

**No counterexample occurs at any tested band start, for any integer \(k>U\).** All 8,426 band polynomials are nonnegative on their full integer domains, not just at the interpolation points.

| \(\mu\) | Tested degrees \(d=jk+r\) | \(k\) | Identically zero | Sometimes zero, never negative | Strictly positive |
|---|---|---:|---:|---:|---:|
| \((3,3,2)\) | \(0\le j\le15,\ 0\le r\le7\) | \(k\ge8\) | 1,644 | 28 | 1,144 |
| \((4,3,2)\) | \(0\le j\le16,\ 0\le r\le10\) | \(k\ge11\) | 2,665 | 25 | 2,920 |

The signed layers \(b_{i,h}=[q^it^hs_\lambda]J_\mu\) were computed from the fixed-content fillings in (2.3), followed by \(p_m\mapsto(1-t^m)p_m\) in (2.4). For \(k>U\), the terms contributing to degree \(jk+r\) are exactly those with \(h<j\), or \(h=j\) and \(i\le r\). Thus the normalized coefficient is a fixed sum of \(b_{i,h}\binom{n-1+(j-h)k+r-i}{n-1}\), a polynomial \(P(k)\) of degree at most \(n-1\).

**Exact sign certificate:** At \(K=U+1\), every forward difference \(\Delta^aP(K)\), \(0\le a<n\), was nonnegative for every band polynomial. Hence \(P(K+m)=\sum_a\Delta^aP(K)\binom ma\ge0\) for every integer \(m\ge0\). Exact real-root isolation independently found no negative interval containing an allowed integer. For example, with \(\mu=(3,3,2)\), \(\lambda=(3,2,2,1)\), and \(d=7k+3\), the Newton coefficients at \(K=8\) were
\[
(74919908,\ 94811922,\ 88145365,\ 59674908,\ 28674220,\ 9280037,\ 1816098,\ 162528).
\]

Increasing \(k\) cannot reveal a counterexample at these band starts. This supports Haglund’s conjecture on the tested domain; it does not decide the other offsets, smaller \(k\), or other shapes.
