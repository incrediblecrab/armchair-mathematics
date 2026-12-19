REPORT:

No counterexample exists in either tested family for any \(n>8192\) and span \(L\le256\). The search exhausted both families without restricting \(n\) to a prescribed sequence.

| Family | Largest fully exhausted span | Gap patterns up to reflection | Patterns requiring endpoint search | Endpoint threshold matches | Exact hits |
|---|---:|---:|---:|---:|---:|
| Five selected weights | 256 | 5,680,480 | 3,646 | 0 | 0 |
| Five jumps | 256 | 5,335,008 | 1,752 | 0 | 0 |

The decisive restriction came from folding each location \(k\) to \(\min(k,N-k)\), with \(N=n\) for weights and \(N=n-1\) for jumps. Let \(r\) be the smallest folded location and \(Z=N-2r\). For another folded location \(r+t\), the ratio \(\binom N{r+t}/\binom Nr\) has numerator factors in \([r+Z-t+1,r+Z]\) and denominator factors in \([r+1,r+t]\). A prime greater than \(\max(256,Z-1)\) in either interval cannot cancel across the intervals or divide any \(D_i\). Across all 8,347,826 endpoint-bounded pairs \((r,Z)\), this exact sieve gave **\(t\le9\)**.

For every surviving gap pattern, integer binary search found **no** \(z\) satisfying even the necessary condition \(A(z)+z-L=B(2L-z)\). Thus no candidate reached the five-binomial-product equality or the four-window certificate. The hypothesis is ruled out through span 256; the unrestricted conjecture remains open.
