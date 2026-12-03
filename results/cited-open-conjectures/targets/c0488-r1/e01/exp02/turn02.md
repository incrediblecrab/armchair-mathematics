REPORT:
**No counterexample occurs in either specified orbit family.** Across all 196,606 nonempty orbit unions, none had \(|V(\ker E_Y)|>H'_{r-m+1}(4,m)\). Rank drops were common, but every equality occurred in the range already covered by Theorem 1.5.

| \(m\) | Nonempty unions | Unions with \(\operatorname{rank}E_Y<|Y|\) | Equalities | Unions outside Theorem 1.5 | Smallest gap \(H'-|V|\) outside it |
|---|---:|---:|---:|---:|---:|
| 3 | 65,535 | 8,646 | 2,383 | 55,307 | 2 |
| 4 | 131,071 | 104,200 | 55 | 130,920 | 3 |

**Closest cases outside Theorem 1.5** (\(\operatorname{rank}E_Y\ge15\)): In \(\mathbb P^3\), mask `0x71b6` selects 21 points of rank 20, so \(r=35-20=15\). Its closure has 22 points (mask `0xf1b6`), versus \(\omega'_{13}=(1,2,0,1)\) and \(H'_{13}=24\). In \(\mathbb P^4\), mask `0x2022` selects 21 points of rank 21, so \(r=70-21=49\). Its closure also has 22 points (mask `0x12022`), versus \(\omega'_{46}=(0,1,2,1,0)\) and \(H'_{46}=25\). To reconstruct the masks, use the specified Jordan blocks with ones on the superdiagonal acting on column vectors; normalize the first nonzero coordinate to 1, order orbits by decreasing size then increasing lexicographic minimum, and number bits from zero.

The counts are **geometric**, not just rational-point lower bounds: every kernel contains \(x_i^3x_j-x_ix_j^3\) for all pairs, so on a chart \(x_i=1\) every common zero satisfies \(x_j^3=x_j\). Among these ternary points, an omitted orbit lies in the zero set exactly when adjoining it leaves the evaluation rank unchanged. Every mask’s rank was independently checked against the dual-code rank on its complement, and direct row reduction confirmed both displayed closures. This exhausts the two proposed searches; it does not settle the conjecture in characteristic three generally.
