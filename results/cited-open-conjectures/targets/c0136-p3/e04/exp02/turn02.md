REPORT:
No counterexample occurs in the five-point stratum at \(p=5\) in genus 13 or 14. The **maximum reduced-denominator exponent is exactly 5 in both genera**, below the conjectured exponents 6 and 7. This rules out the proposed excess across the entire stratum; it does not establish a deficit for \(D_g\), which includes other numbers of marks.

| \(g\) | Unordered tuples tested | Counts at denominator exponents \(0,1,2,3,4,5\) | Maximizing tuple | Reduced integral |
|---:|---:|---|---|---|
| 13 | 748 | 13, 46, 162, 346, 172, 9 | \((2,2,2,2,33)\) | \(117811817/30370320927824648601600000\) |
| 14 | 1,014 | 13, 35, 147, 284, 466, 69 | \((2,2,2,2,36)\) | \(79764041/3748565325948642341683200000\) |

For the starting tuple, the reduced integral is
\[
\langle\tau_2\tau_3\tau_7\tau_{12}\tau_{17}\rangle_{13}
=\frac{236162728234429703474969}{13747192582685868403741163520000}.
\]
Its valuation is \(-4\). The double-factorial product has valuation \(13\), so the normalized coefficient \(J_a\) has valuation **9** and vanishes modulo \(5^7\). Distinct exponents did not prevent the cancellation.

The scan used exact DVV values in genera \(0\) through \(6\) to reconstruct \(P_5\), then evaluated (3-21) using the determinants (3-27) and divided by the Vandermonde to recover individual coefficients. It retained every partition of \(3g+2\) into five parts at least 2; off-degree integrals vanish. Direct DVV evaluation also gave the displayed starting integral and both maximizers.
