REPORT:

**No counterexample among the nine requested cases.** All 11,078 coefficients on the computed supports are strictly positive. In every case the support is the full interval \([5k,D]\), with coefficient \(2\) at \(5k\) and \(1\) at \(D\).

| \(m\) | \(\lambda\) | \(\mu\) | \(D\), \(k=2\) | \(D\), \(k=3\) | \(D\), \(k=5\) |
|---:|---|---|---:|---:|---:|
| 4 | \((16,10,5)\) | \((12,9,6,4)\) | 383 | 558 | 908 |
| 6 | \((22,14,7)\) | \((18,13,8,4)\) | 727 | 1070 | 1756 |
| 8 | \((28,18,9)\) | \((24,17,10,4)\) | 1183 | 1750 | 2884 |

I computed the full normalized coefficient \(A=[P_\mu(t)]J_\lambda(t^k,t)/(1-t)^{|\lambda|}\) with \(t\) indeterminate, using the four-variable Macdonald eigenvalue recursion and Hall–Littlewood symmetrization. Every polynomial division was exact. As a reproducibility check, at \((m,k)=(4,2)\), \([t^{196}]A=10511733407537821900345773992\).

The collision **does produce a pole, but not a negative coefficient**. In all nine cases the hook normalization \(F_\lambda\) has order exactly six at \(\Phi_{km+1}(t)\), while \(A\) has order zero. Thus the monic transition coefficient \(A/F_\lambda\) has a pole of order exactly six, fully canceled by normalization. This collision test favors positivity on the tested grid; it does not settle Conjecture 1.5.
