REPORT:

**No counterexample.** At \(k=2\), every eligible period-three template admits a \((5:2)\)-coloring at **every** circumference divisible by three. The same holds for period two at every even circumference. The hypothesis is dead on these ranges; the general conjecture remains unresolved.

The cylinders have four rows, cyclic columns \(i\bmod n\), and a length-three diagonal from \((i,j)\) to \((i+1,j+1)\) in every cell. Each horizontal and vertical path independently has length \(1,2,\) or \(3\), repeated with the indicated column period. Counts include templates of smaller period and distinguish labeled phases.

| Period | Circumference \(n\) | Exact result after filtering for odd girth at least 7 |
|---|---|---|
| 1 | \(3\) through \(12\) | All 10,656 eligible template–circumference pairs certified |
| 2 | Every even \(n\ge4\) | All 1,498,176 eligible templates certified at each \(n\) |
| 3 | \(n=3\) | All 818,467,320 eligible templates certified |
| 3 | Every \(n=3r,\ r\ge2\) | All 1,833,767,424 eligible templates certified at each \(n\) |

The period-three certificate uses the ten 2-subsets of \([5]\) as labels. A path of length \(L\) is feasible exactly when its endpoint labels are connected by an \(L\)-step walk of consecutively disjoint labels. Exact row transfer certified 1,729,502,208 of the templates for \(r\ge2\) by repeating one colored block unchanged. For the remaining 104,265,216, a block permits **both** seam permutations \(g=(123)\) and \(g^{-1}\). Two blocks close using \(g,g^{-1}\); three close using \(g^3=1\). Concatenation covers every \(r\ge2\). Thus for any nonnegative weights of total \(W\) and maximum independent weight \(A\), the five independent color classes give \(2W\le5A\) exactly.

The proposed control is strictly below threshold. At \(n=6\), take all horizontals of length one and all verticals of length two except the middle vertical in columns \(0,3\), of length three. This graph has 80 vertices, odd girth 7, and **\(\chi_f=7/3\)**. Unit weight on the two translates of the seven-cycle through \((0,1),(0,2),(1,2)\), and zero elsewhere, gives \(W=14,\ A=6\) by the 16-state cyclic transfer. For the matching upper certificate, the six core columns map to \(C_7\) as `0255, 1166, 2050, 1146, 0050, 1166` in row order. Each path extends by unit steps modulo seven, and residue \(s\) receives the three colors \(\{s,s+2,s+4\}\bmod 7\).
