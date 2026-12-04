REPORT:

**No counterexample in the requested scan.** All 89 normalized Hall–Littlewood coordinates were polynomials in \(\mathbb Z_{\ge0}[t]\). Across degrees \(0\) through \(U=k\bigl(\binom L2+\binom B2\bigr)+n(\mu)\), exactly **229,985 coefficients were positive and 9,453 were zero**. Every zero lay below the support; every support ended at \(U\), with coefficient \(1\) at both endpoints.

| Tail \(\delta\) | Tested \(m\) | Polynomials | Exact support in every tested case |
|---|---:|---:|---|
| \((m,m,m)\) | \(3\)–\(8\) | 24 | \([k(3m-1),U]\) |
| \((m+1,m,m-1)\) | \(3\)–\(7\) | 20 | \([k(3m-3),U]\) |
| \((m,m,1)\) | \(4\)–\(12\) | 45 | \([k(m+1),U]\) |

I computed the row coordinates by the supplied tableau formula, applied the one-box Pieri and branching subtraction, and multiplied by the normalized integral hooks. Every denominator factor \(1-t^e\) divided out with zero remainder before the coefficient scan.

As an independent check, four-variable Macdonald branching and the Hall–Littlewood extraction kernel (4.2) reproduced the supports, endpoint coefficients, and midpoint coefficients in five cases. For the first rectangular case, \(\lambda=(9,8)\), \(\mu=(8,3,3,3)\), \(k=3\), the support is exactly \([24,210]\) and \([t^{117}]C_3=81{,}083{,}736{,}992{,}590\).

The proposed subtraction did not produce a negative coefficient, even for tails with three removable corners. This rules out the tested parameters and favors Conjecture 1.5, without settling the untested cases.
