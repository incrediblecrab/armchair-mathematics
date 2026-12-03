REPORT:

**No counterexample.** Across all six values of \(k\), 6,707 swaps changed the level counts. Of these, 61 produced unrooted copies of \(C\). The remaining 6,646 swaps produced 150 nonisomorphic rivals, all with **strictly larger** distance spectral radius than \(C\).

Every rival was excluded by the prescribed test. With \(y=D(C)^{12}\mathbf1\), exact integer cross-multiplication gave
\[
\rho(T)\ \ge\ \frac{y^\top D(T)y}{y^\top y}
\ >\ \max_v\frac{(D(C)y)_v}{y_v}
\ =\ U_{12}(C)\ \ge\ \rho(C).
\]
Thus no swap survived pruning or even gave a negative Rayleigh change.

Let \(g_k=\min_T(\rho(T)-\rho(C))\) over the nonisomorphic rivals at each \(k\). Exact power-ratio bounds at \(t=32\), combined with the Rayleigh exclusions, gave these enclosures:

| \(k\) | \(n\) | Rival classes | Certified interval for \(10^6 g_k\) |
|---:|---:|---:|---:|
| 8 | 77 | 13 | [5,178,008, 5,178,009] |
| 9 | 80 | 8 | [5,012,067, 5,012,068] |
| 10 | 83 | 35 | [4,136,058, 4,136,059] |
| 17 | 104 | 41 | [1,523,934, 1,523,935] |
| 18 | 107 | 14 | [5,287,628, 5,287,629] |
| 19 | 110 | 39 | [1,586,456, 1,586,457] |

The closest rival occurred at \(k=17\), one expansion before the second root branch filled, and still lost by at least \(1.523934\). This rules out the proposed exchange hypothesis at all six parameters; it supports, but does not prove, the unrestricted conjecture.
