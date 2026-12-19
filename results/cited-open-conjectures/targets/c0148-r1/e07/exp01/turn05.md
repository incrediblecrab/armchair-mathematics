REPORT:

**No counterexample exists at size 13.** For every \(\mu\vdash13\) and every \(m=-k\ge1\), all Schur coefficients of \(F_m=q^{Bm}J_\mu(x;q,q^{-m})/(q-1)^{13}\) lie in \(\mathbb Z_{\ge0}[q]\), where \(B=\sum_c(\operatorname{leg}(c)+1)\). Both priority cases had vanishing diagonals, but no negative coefficient below them.

| \(\mu\) | \(m\) | Nonzero Schur coefficients | Positive scalar coefficients | Unique dominance-maximal survivor \(\lambda\) and its coefficient |
|---|---:|---:|---:|---|
| \((5,4,3,1)\) | 1 | 32 of 53 in the dominance ideal | 590 | \((4,3,3,2,1)\): \(q^{13}(1+q)^6\) |
| \((7,4,2)\) | 2 | 65 of 79 in the dominance ideal | 2,232 | \((6,4,2,1)\): \(q^{22}(1+q)^7(1+q+q^2)^3\) |

For the 83 shapes not covered by the paper’s hook and two-column results, I reconstructed the generic Schur arrays **before specialization**, using vertical Pieri recursion, (1.1), and three-prime CRT with modulus exceeding twice the coefficient bound from (2.5). For \(1\le m\le D=\sum_c\operatorname{arm}(c)\), all 1,631 shape–parameter pairs divided exactly. Of 33,455,223 scalar coefficients scanned, **30,791,640 were positive and the rest zero**.

For \(m>D\), exact division at \(m=D+1,\ldots,D+13\) certified divisibility throughout the tail: each numerator derivative of order \(r<13\) at \(q=1\) is a polynomial in \(m\) of degree at most \(r\). All **30,003,675 fixed-residue** and **9,265,256 mixed** forward differences were nonnegative. These are the binomial-basis coefficients of the degree-at-most-12 tail polynomials, so the certificate covers every larger \(m\), not just the sampled values.

The proposed size-13 failure is therefore ruled out. Combined with the supplied results through size 12, any counterexample must have size at least 14; the unrestricted conjecture remains open.
