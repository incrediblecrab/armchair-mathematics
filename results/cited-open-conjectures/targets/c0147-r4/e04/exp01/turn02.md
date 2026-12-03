REPORT:

**No counterexample exists in the six specified batches.** Of the 288 Schur coefficient polynomials indexed by \(\lambda\le\mu\), 14 vanish identically. The other 274 are palindromic and strictly positive at every degree between their first and last nonzero terms. Across all six batches, **26,838 individual \(q\)-coefficients are positive and none is negative**. Schur coefficients outside the dominance range vanish by triangularity.

| \(\mu\) | \(k\) | Numerator degree bound \(L\) | Nonzero polynomials | Zero polynomials | Positive \(q\)-coefficients |
|---|---:|---:|---:|---:|---:|
| \((5,4,2,1)\) | 3 | 86 | 37 | 6 | 2,537 |
| \((5,4,2,1)\) | 4 | 109 | 42 | 1 | 3,782 |
| \((5,4,2,1)\) | 5 | 132 | 43 | 0 | 4,835 |
| \((5,4,3,1)\) | 3 | 97 | 47 | 6 | 3,637 |
| \((5,4,3,1)\) | 4 | 123 | 52 | 1 | 5,298 |
| \((5,4,3,1)\) | 5 | 149 | 53 | 0 | 6,749 |

**Exactness.** For each batch, all \(L+1\) points \(q=2,\ldots,L+2\) were nonsingular modulo \(p=2^{127}-1\). At each point, solving the monic Schur-basis orthogonality equations from (2.1) and multiplying by the cell product (1.1) gave the values of every numerator \(B_\lambda=[s_\lambda]J_\mu(x;q,q^k)\). Interpolation and the bound \(\lvert[q^d]B_\lambda\rvert\le n!(2n)^n<p/2\) uniquely recovered the signed integer coefficients. Each of the \(n=|\mu|\) successive divisions by \(1-q\) had zero remainder over \(\mathbb Z\); the counts above come from inspecting the resulting coefficients, not from moment tests.

This rules out the proposed negative-coefficient hypothesis for these shapes and parameters, without settling Haglund’s conjecture in general.
