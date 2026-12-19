REPORT:
**No counterexample found.** For \(G(2,1,4)\) with two rows and ordered column parities \((0,0,1,1)\), neither \(q=1\) nor \(q=2\) produced a rank jump modulo 101 in any swap block. The classical harmonic nullities in this parity sector are **10** at bidegree \((5,5)\) and **4** at \((6,6)\).

The signs below are eigenvalues of the column swaps \((12)\) and \((34)\), respectively. The last column gives the rank obtained at **each** of \(q=0,1,2\) over \(\mathbb F_{101}\).

| Bidegree | Swaps | Rows × columns | Rank over \(\mathbb Q\) at \(0\) | Classical nullity | Rank mod 101 at each \(q\) |
|---|---|---:|---:|---:|---:|
| \((5,5)\) | \(++\) | 225 × 116 | 115 | 1 | 115 |
| \((5,5)\) | \(+-\) | 171 × 100 | 98 | 2 | 98 |
| \((5,5)\) | \(-+\) | 159 × 96 | 94 | 2 | 94 |
| \((5,5)\) | \(--\) | 113 × 80 | 75 | 5 | 75 |
| \((6,6)\) | \(++\) | 641 × 252 | 252 | 0 | 252 |
| \((6,6)\) | \(+-\) | 507 × 220 | 219 | 1 | 219 |
| \((6,6)\) | \(-+\) | 491 × 220 | 219 | 1 | 219 |
| \((6,6)\) | \(--\) | 381 × 188 | 186 | 2 | 186 |

The matrices included every feasible positive even-order derivative. In divided powers, raising residual column \(C_j\) by the derivative index gives the source with coefficient \(1+q|C_j|\), multiplied by the sign needed to put the source in canonical swap order. Fraction-free elimination gave the classical ranks; integer kernel basis vectors were checked against every row.

The mixed-parity hypothesis looks unpromising in these bidegrees. The \((6,6),++\) block has full column rank already at zero, so its formal nullity is also zero. For the other seven blocks, the matching modular ranks are **a screen, not a proof of equality for formal \(q\)**.
