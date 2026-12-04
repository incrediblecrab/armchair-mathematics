REPORT:

**Every twist in the complete scans failed the length-one latin test.** Exact computation and Sylow reduction excluded all nonidentity twists for 12 of the 26 sporadic socles. Combining the new odd-order computations with the prime-power obstruction in the supplied research log closes three more: \(\mathrm{Suz},\mathrm{Fi}_{22},\mathrm{O'N}\), including their outer twists. The sporadic hypothesis is supported, not settled. No finite latin quandle or augmentation-zero idempotent was found.

**Ten complete class censuses.** Of 258 nonidentity classes, 236 had \(\alpha^r\) conjugate to \(\alpha\) for some \(1<r<|\alpha|\). The other 22 were involution classes. For these, the certificate was the exact integer
\[
k_C(h)=|\{c\in C:ch\in C\}|.
\]
If \(1\ne h\in H=C_J(\alpha)\) and \(k_C(h)>0\), then \(c\) and \(ch\) are distinct members of \(C\) in the same coset \(cH\).

The table uses **class sizes** to identify involutions without relying on ATLAS letter conventions. An inner entry is \(|C|:k_C(\alpha)\). An outer entry is \(|C|:[k_C(h)]\), evaluated on **every** inner involution class in the order listed. In each outer case \(|H\cap T|\) was even, so at least one of those target classes meets \(H\).

| Socle | Nonidentity inner / outer classes | Inner involution certificates | Outer involution certificates |
|---|---:|---|---|
| \(M_{11}\) | 9 / 0 | \(165:12\) | — |
| \(M_{12}\) | 14 / 9 | \(495:30,\ 396:20\) | \(792:[24,32]\) |
| \(M_{22}\) | 11 / 10 | \(1155:50\) | \(330:[14],\ 1386:[30]\) |
| \(M_{23}\) | 16 / 0 | \(3795:98\) | — |
| \(M_{24}\) | 25 / 0 | \(11385:196,\ 31878:202\) | — |
| \(J_1\) | 14 / 0 | \(1463:30\) | — |
| \(J_2\) | 20 / 11 | \(315:10,\ 2520:32\) | \(1800:[120,20]\) |
| \(\mathrm{HS}\) | 23 / 18 | \(5775:110,\ 15400:72\) | \(1100:[20,2],\ 23100:[260,90]\) |
| \(\mathrm{McL}\) | 23 / 14 | \(22275:210\) | \(113400:[840]\) |
| \(\mathrm{Co}_3\) | 41 / 0 | \(170775:630,\ 2608200:792\) | — |

The 236 power certificates can also be recorded compactly. After composing the computed conjugations where necessary, the following \(r\) works for **every** tested class of the indicated order, with one exception: the two outer \(M_{12}\) order-12 classes whose squares have class size 15840 use \(r=11\).

| \(r\) | Orders \(|\alpha|\) |
|---:|---|
| 2 | 3, 7, 21, 23 |
| 3 | 4, 8, 11, 22 |
| 4 | 5, 9, 15 |
| 5 | 6, 12, 18, 24 |
| 7 | 19 |
| 9 | 10, 14, 20 |
| 19 | 30 |

**The two larger Conway groups.** For \(\mathrm{Co}_2\) and \(\mathrm{Co}_1\), the computation covered every odd-prime-order power by Sylow reduction. All order-four elements were inverse-fused: the odd-index monomial subgroups had respectively 22 and 15 order-four classes, with no exceptions. These proper-power tests suffice because latinity would forbid two distinct powers of \(\alpha\) from being conjugate in \(J\). The remaining involution coefficients were:

| Socle and involution identifier | Target \(h\) in the centralizer | \(k_C(h)\) |
|---|---|---:|
| \(\mathrm{Co}_2\), 52 fixed lines out of 2300 | \(h=b,\ |b|=20,\ \alpha=b^{10}\), draw 11 of run 10 | 20 |
| \(\mathrm{Co}_2\), 140 fixed lines | \(h=b^2,\ |b|=12,\ \alpha=b^6\), draw 13 of run 10 | 6 |
| \(\mathrm{Co}_2\), 284 fixed lines | Diagonal sign changes: \(\alpha,h\) from the least weight-16 and weight-8 Golay words vanishing in coordinates 0 and 1 | 70 |
| \(\mathrm{Co}_1\), lift square \(+I\), absolute trace 8 | Coordinate \(M_{24}\) class of cycle shape \(1^2 2^2 3^2 6^2\) | 6 |
| \(\mathrm{Co}_1\), lift square \(+I\), absolute trace 0 | Coordinate \(M_{24}\) order-11 class | 33 |
| \(\mathrm{Co}_1\), lift square \(-I\), absolute trace 0 | Coordinate \(M_{24}\) order-5 class | 150 |

The 284-fixed-line case shows why testing only \(h=\alpha\) is insufficient: **\(k_C(\alpha)=0\)** exactly, although the commuting weight-8 target gives 70.

**Fischer class certificates.** Let \(C\) be the Fischer transpositions, \(x,y\in C\) distinct and commuting, \(h=xy\), and \(D=h^J\). The ordered decompositions of \(h\) into transpositions are precisely \((x,y),(y,x)\). The pair-product class \(D\) also fails, with the following separate coefficients:

| Socle | Sector of \(C\) | \(|C|\) | \(|D|\) | \(k_C(h)\) | \(k_D(h)\) |
|---|---|---:|---:|---:|---:|
| \(\mathrm{Fi}_{22}\) | Inner | 3510 | 1216215 | 2 | 1782 |
| \(\mathrm{Fi}_{23}\) | Inner | 31671 | 55582605 | 2 | 14058 |
| \(\mathrm{Fi}_{24}'\) | Outer | 306936 | 4860485028 | 2 | 130572 |

**Unresolved scope.** GAP/CTblLib was unavailable, so this was not a complete ordinary-table scan. After the certified prime exclusions and the supplied prime-power obstruction, the unclosed cases are confined to mixed-order classes whose odd prime divisors **all** lie in the indicated set, in either sector where applicable:

| Socle | Remaining possible odd prime divisors |
|---|---|
| \(J_3,\ \mathrm{Fi}_{23}\) | 3 |
| \(J_4\) | 11 |
| \(\mathrm{He},\ \mathrm{Fi}_{24}'\) | 3, 7 |
| \(\mathrm{Ru}\) | 5 |
| \(\mathrm{HN},\ \mathrm{Ly}\) | 3, 5 |
| \(\mathrm{Th},\ B\) | 3, 5, 7 |
| \(M\) | 3, 5, 7, 11, 13 |

These are bounds on the **unscanned** classes, not classes that passed a latinity test; previously excluded individual classes remain excluded. Every certified length-one failure rules out all factor-cycle lengths for that twist. None constitutes a counterexample to the finite latin augmentation conjecture.
