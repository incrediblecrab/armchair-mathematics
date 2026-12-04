REPORT:
No six-hit seed exists in the specified range. For every \(1\le v\le100{,}000\), the exact divisor search found **zero** coprime \(u>21v\) satisfying even the two \(h=9\) conditions.

Specifically, for each same-parity factor pair \(ef=77v^2\) with \(0<e\le f\), the search formed \(c=(e+f)/2\). Taking \(c=u-9v\), a candidate requires \(c>12v\), \(\gcd(c,v)=1\), and \(c+18v\in L(77v^2)\). None passed. Thus the search exhausted all eligible \(u\) without imposing an upper cutoff on \(u\).

No candidate reached the \(h=21\) tests, so there were no seeded 57-term windows to compare with the benchmark’s 12 hits. This rules out the proposed construction for \(v\le100{,}000\); it gives no counterexample and leaves the conjecture open.
