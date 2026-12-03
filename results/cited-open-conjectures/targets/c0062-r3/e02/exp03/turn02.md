REPORT:
No counterexample occurs for the six specified \((m,k)\). After exact hook normalization, all six Hall–Littlewood coordinates are integer polynomials with gap-free support. Across them, **1,140 coefficients are strictly positive**, and both endpoint coefficients are \(1\) in every case.

| \(m\) | Size of \([\rho,\eta]\) | Support at \(k=2\) | Support at \(k=5\) | Top four coefficients, highest degree first, for both \(k\) |
|---:|---:|---:|---:|---|
| 7 | 29 | \([8,119]\) | \([20,197]\) | \(1,20,209,1518\) |
| 8 | 34 | \([8,146]\) | \([20,233]\) | \(1,23,275,2275\) |
| 10 | 38 | \([8,209]\) | \([20,314]\) | \(1,29,434,4464\) |

I computed \(r=[P_\rho(t,t^k)]W_\eta(t)\) by four-variable horizontal-strip branching and descending monomial subtraction on \([\rho,\eta]\). I then multiplied \(r\) by \(\prod_{s\in\rho'}[k\,\mathrm{arm}(s)+\mathrm{leg}(s)+1]_t\). Every denominator canceled exactly before the coefficient scan.

The lower endpoint was \(4k\) throughout, and the upper endpoint was \(k\,n(\rho)+n(\eta')\). The proposed six cases are therefore ruled out as counterexamples; they favor Conjecture 1.5 without settling it.
