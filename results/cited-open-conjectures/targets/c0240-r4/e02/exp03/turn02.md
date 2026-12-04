REPORT:

**No counterexample exists for \(n=11\) and \(|B|\in\{4,5\}\).** The exact maximum family sizes are **128** and **64**, respectively, giving densities \(1/16\) and \(1/32\). The certificates rule out every agreement code at these parameters, not just unions of toggle-space cosets.

The table gives one certificate for each affine class of \(B\). Integers are 11-bit masks with bit \(i\) representing residue \(i\). For each row, the exact check was: **every nonempty XOR of the listed generators has nonzero bitwise AND with every cyclic shift of \(B\)**.

| \(B\) mask | Affine orbit size | Row-space generators |
|---:|---:|---|
| 15 | 55 | 1809, 290, 580, 1160 |
| 23 | 110 | 1193, 706, 780, 1328 |
| 27 | 55 | 101, 646, 1320, 1616 |
| 39 | 110 | 345, 906, 1812, 1248 |
| 31 | 55 | 1057, 1090, 1156, 1288, 1552 |
| 47 | 110 | 145, 706, 1796, 280, 1120 |
| 55 | 110 | 457, 1546, 1292, 592, 1184 |
| 79 | 110 | 1201, 658, 276, 552, 1472 |
| 93 | 55 | 1571, 134, 394, 1328, 1728 |
| 151 | 22 | 1097, 802, 588, 1584, 960 |

**Why this proves the bound:** Write \(k=|B|\) and \(L\) for the span of the generators. The check implies \(|L|=2^k\). Two distinct words in one coset of \(L\) differ somewhere on *every* translate of \(B\). Hence they cannot agree on a translate, much less both contain one in their intersection. A \(B\)-translate-intersecting family therefore takes at most one word from each of the \(2^{11-k}\) cosets. All sets containing \(B\) attain that bound. Affine maps preserve translates, and the enumerated orbits cover all 330 four-sets and 462 five-sets.

The toggle search found **768** inequivalent eligible instances for \(k=4\) and **773** for \(k=5\), with at most **47** and **21** good cosets, respectively. All 24 highest-count instances had \(k=4\); their quotient obstructions were also checked directly. No clique can reach 33 or 17 cosets: expanding it would exceed the certified word bound. **The hypothesis is ruled out at the proposed parameters; the general conjecture remains undecided by this computation.**
