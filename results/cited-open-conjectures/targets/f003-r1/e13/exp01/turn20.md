REPORT:

**All 14 classes tested in the full ambient groups \(J_3\), \(J_3{:}2\) (outer classes), and \(\mathrm{Ru}\) have a collision already in \(\langle s\rangle\).** No proper cyclic overgroup was needed. The four-sporadic hypothesis is supported but not settled: for \(J_4\) and \(\mathrm{Fi}_{23}\), the computations certify collisions for classes meeting specified subgroups, not a complete ambient census. No finite latin counterexample was found.

### Exact ambient collision ledger

In every row \(D=C,\ a=1,\ h=s^b\). The notation \(m[z]\) gives the element order and its centralizer order in the simple socle. A grouped row gives the stated count **for each class**, not their sum.

| \(J\) | \(C\) | \(b\) | \(h^J\) | Exact \(k_C(h)\) |
|---|---|---:|---|---:|
| \(J_3\) | order 6 | 3 | \(2[1920]\) | 97,280 |
| \(J_3\) | order 12 | 6 | \(2[1920]\) | 390,560 |
| \(J_3{:}2\) | outer order 6 | 2 | \(3[243]\) | 623,187 |
| \(J_3{:}2\) | outer order 12 | 6 | \(2[1920]\) | 1,438,400 |
| \(J_3{:}2\) | outer order 18, all three classes | 6 | \(3[243]\) | 624,564 |
| \(J_3{:}2\) | outer order 24, both classes | 12 | \(2[1920]\) | 318,560 |
| \(\mathrm{Ru}\) | \(10[40]\) | 5 | \(2[245760]\) | 115,476,480 |
| \(\mathrm{Ru}\) | \(10[20]\) | 5 | \(2[116480]\) | 381,833,088 |
| \(\mathrm{Ru}\) | order 20, class fixed by cubing | 10 | \(2[245760]\) | 390,156,288 |
| \(\mathrm{Ru}\) | order 20, both classes interchanged by cubing | 10 | \(2[245760]\) | 363,024,384 |

For \(J_3\) and its extension the coefficient was computed by exact orbit counting. For example, for inner order 6, exactly 1,216 of the 26,163 involutions \(z\) satisfy \(sz\in C\). Double counting gives \(k_C(s^3)=2{,}093{,}040\cdot1{,}216/26{,}163=97{,}280\). For \(\mathrm{Ru}\), the ordinary character table was reconstructed: exhaustive enumeration in the dual virtual-character lattice gave exactly 72 signed norm-one vectors, accounting for all 36 irreducibles up to sign. The displayed counts use the character sum over all 36.

### Partial ambient results

For \(J_4\), the full \(11\)-normalizer \(Y=11^{1+2}{:}(5\times 2.S_4)\) had 49 classes, exactly three of mixed \(\{2,11\}\)-order. The last column combines pairs from \(Y\) and \(\mathrm{PSU}_3(11){:}2\), subtracting their counted overlap. It is **not** an exact \(J_4\) coefficient.

| \((|s|,|C_Y(s)|)\) | Target \(h\) | Exact \(k_{s^Y}(h)\) | Certified \(k_{s^{J_4}}(h)\) lower bound |
|---|---|---:|---:|
| \((22,22)\) | \(s^2\) | 13,189 | 610,808 |
| \((22,264)\) | \(s^2\) | 1,089 | 33,033 |
| \((44,44)\) | \(s^4\) | 6,534 | 136,972 |

For \(\mathrm{Fi}_{23}\), all 27 mixed \(\{2,3\}\)-order classes of \(S_{12}\) gave positive exact local coefficients: **16 of order 6, nine of order 12, one of order 18, and one of order 24**. For example, take \(s=(1\,2\,\ldots\,12)\) and \(h=s^6\), a product of six transpositions. The exact \(S_{12}\) coefficient is **5,702,400**, obtained from the ordinary character sum and checked by direct involution enumeration. Thus the ambient coefficient is at least 5,702,400. The 27 local classes need not give 27 distinct ambient classes.

**Verified all-zero cyclic-target survivors: none.** What remains unclassified is whether every relevant \(J_4\) or \(\mathrm{Fi}_{23}\) class meets the tested subgroups; exact ambient coefficients for those two groups were not obtained. Every positive count above excludes latinity for the corresponding ambient class: \(c^{-1}c'=h\ne1\) with \(h\) commuting with \(s\) gives distinct inputs with \(csc^{-1}=c's(c')^{-1}\).
