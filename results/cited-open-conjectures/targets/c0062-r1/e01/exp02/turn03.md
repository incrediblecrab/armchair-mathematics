REPORT:
**No counterexample in the tested family.** All nine normalized Hall–Littlewood coefficients were strictly positive at every degree in the inclusive intervals below and zero outside. Both endpoint coefficients were \(1\) in every case.

| Target \(\mu\) | \(k=2\) | \(k=3\) | \(k=4\) |
|---|---:|---:|---:|
| \((7,5,3,1)\) | 28–254 | 42–374 | 56–494 |
| \((8,6,4,2)\) | 40–400 | 60–590 | 80–780 |
| \((9,7,5,3)\) | 52–578 | 78–854 | 104–1130 |

For each \(k\), I computed the full coefficient polynomial \(S_\rho=(q;q)_{|\rho|}Q_\rho[1/(1-q);t]/(1-t)^{|\rho|}\), with \(q=t^k\), by the stated horizontal-strip recurrence using exact integers. The sign scan included all 454 nonempty subpartitions of \((9,7,5,3)\), each with source \((|\rho|)\): **none of the 1,362 polynomials had a negative coefficient**. Each also passed the independent normalization check
\[
S_\rho(1)=\frac{|\rho|!}{\prod_i\rho_i!}\prod_i\prod_{j=0}^{\rho_i-1}(1+kj).
\]

The signed four-column strip weights do not yield a negative coefficient after summation. This rules out the proposed counterexamples and supports, but does not prove, Conjecture 1.5.
