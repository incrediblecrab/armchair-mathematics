REPORT:

**No counterexample occurs in the requested windows.** For the three logged shapes, the fourth band \(3k\le d<4k\), \(2\le k\le16\), contained **39,466 positive coefficients, 629 zeros, and no negatives**. The five specified pairs also passed for every \(k\ge3\), including the unbounded range certified by forward differences.

| \(\mu\) | Dominated \(\lambda\) tested | Positive | Zero | Negative |
|---|---:|---:|---:|---:|
| \((5,5,2,2)\) | 67 | 8,911 | 134 | 0 |
| \((6,5,2,2)\) | 102 | 13,557 | 213 | 0 |
| \((6,5,3,2)\) | 128 | 16,998 | 282 | 0 |

The fourth layer mattered: omitting \(t^3\) made **36 exact zeros look positive**. For example, at \(\mu=(5,5,2,2)\), \(\lambda=(5,3,3,3)\), \(k=2\), \(d=6\), the contributions from \(t^0,t^1,t^2,t^3\) were \(560-694+136-2=0\).

For the all-\(k\) calculation, each count below is **positive / zero**; there were no negative values or negative differences. The direct column covers \(3\le k\le A=\sum_i\binom{\mu_i}{2}\).

| \(\mu\) | \(\lambda\) | Degrees | \(A\) | Direct coefficients | Fixed-\(r\) differences | Mixed differences |
|---|---|---|---:|---:|---:|---:|
| \((7,5,3,2,2)\) | \((4,4,4,4,2,1)\) | \(0\le d<4k\) | 36 | 2,516 / 136 | 2,142 / 670 | 589 / 171 |
| \((7,5,3,2,2)\) | \((5,4,4,3,2,1)\) | \(0\le d<4k\) | 36 | 2,550 / 102 | 2,143 / 669 | 589 / 171 |
| \((7,5,3,2,2)\) | \((4,4,4,3,2,2)\) | \(0\le d<4k\) | 36 | 2,516 / 136 | 2,142 / 670 | 589 / 171 |
| \((7,5,3,3,1)\) | \((4,4,4,4,2,1)\) | \(3k\le d<4k\) | 37 | 700 / 0 | 722 / 0 | 190 / 0 |
| \((6,6,3,3)\) | \((5,4,4,4,1)\) | \(3k\le d<4k\) | 36 | 663 / 0 | 666 / 0 | 171 / 0 |

The calculation fixed the leading Schur coefficient by (1.1) and recovered the lower coefficients by orthogonality (2.1), using exact integer arithmetic modulo \((q^{64},t^4)\) for the finite scan and retaining \(q^0,\ldots,q^A\) for the all-\(k\) pairs. For \(d<4k\), the four layers give the **full** normalized coefficient: at the delayed-onset pair \(((7,5,3,2,2),(4,4,4,4,2,1))\), for example, \(k=3,d=11\) gives \(1{,}144{,}846-325{,}628+17{,}624-119=836{,}723\).

For \(k>A\), writing \(d=jk+r\), the binomial sum has total degree at most \(|\mu|-1\) in the indicated region coordinates: \(k-A-1\) at fixed \(r\le A\), or \((k-r-1,r-A-1)\) for \(r>A\). The tables count all Newton differences through that degree. Their nonnegativity certifies the entire integer range, not just sampled \(k\). In particular, both perturbation pairs are **strictly positive throughout the fourth band** for every \(k\ge3\). This rules out the proposed windows as a source of counterexamples and favors Haglund’s conjecture without proving it in general.
