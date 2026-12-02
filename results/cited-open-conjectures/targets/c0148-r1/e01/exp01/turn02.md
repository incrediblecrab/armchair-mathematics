REPORT:

**No counterexample.** For \(m=2,3,4,5\), I computed every coefficient \([q^d s_\lambda]F\) with \(\ell(\lambda)\le 3\). Exactly 1,625 were positive and none were negative. The computation used the signed-row transfer from (2.5), the three-variable Vandermonde to extract Schur coefficients, and exact division by \((q-1)^{|\mu|}\).

| \(m\) | \(\mu\) | Target \(\nu\) | Nonzero / tested Schur coefficients | Lowest–highest \(q\)-degree at \(\nu\) | \(([s_\nu]F)(1)\) |
|---:|---|---|---:|---:|---:|
| 2 | \((6,3)\) | \((4,3,2)\) | 2 / 12 | 10–23 | 1,728 |
| 3 | \((8,4)\) | \((6,4,2)\) | 5 / 19 | 22–48 | 622,080 |
| 4 | \((10,5)\) | \((8,5,2)\) | 8 / 27 | 39–81 | 248,832,000 |
| 5 | \((12,6)\) | \((10,6,2)\) | 13 / 37 | 61–122 | 130,636,800,000 |

In every case, \([s_\mu]F=0\), but \([s_\nu]F\) had lowest and highest coefficients both equal to \(1\). More precisely, among the tested shapes, \([s_\lambda]F\ne0\) **exactly when \(\lambda\le\nu\) in dominance order**.

The triple-resonance hypothesis is dead as a counterexample strategy. The supplied two-row expansion explains why beyond these four computations: its denominators cancel against numerator factors and \(C\), leaving nonnegative polynomial weights on Schur-positive products \(e_a[XY]e_b[XY]\). This rules out the proposed family, not Wilson’s conjecture in general.
