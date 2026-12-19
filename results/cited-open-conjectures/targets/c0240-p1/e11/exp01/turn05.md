REPORT:

**No counterexample: the maximum is exactly \(1024\) throughout the full-cycle class.** This holds for every cyclic ambient order when \(|D|=10\), \(D\) contains a full cycle of a step \(s\) of order \(4\le m\le10\), and \(|D\cap(D+s)|\ge7\). The upper bound was certified by exact computation; all \(1024\) holes \(H\subseteq D\) attain it. The resulting maximum density is \(1024/2^n=2^{-|B|}\). This excludes the proposed route to a counterexample, not counterexamples for arbitrary \(B\).

**Exact search.** Of **66,970 marked affine representatives**, minimum-placement anchor bounds excluded 66,802, repeated compatible-neighborhood bounds excluded 15, and exact weighted clique search excluded the remaining 153. None were unresolved. For a hole \(H\), the mask was \(P(H)=\{t:H\subseteq D+t\}\); two holes are compatible exactly when their masks meet. Enumerating the \(1024\) subsets of \(D\) gives the exact global weight of every mask containing placement zero, since every hole with such a mask lies in \(D\). Translation supplies the other weights. For \(q=3\), only two parameter triples needed more than the anchor bound: 9 representatives at \((m,q,Q)=(4,3,4)\) and 6 at \((4,3,6)\).

**Why the finite search covers arbitrary orders.** Write the occupied coset residues as \(0=a_0<a_1<\cdots<a_q<Q\), with step \(s=Q\) after normalization. The computation retained the integer carry of every equality between two triple sums of these residues. It enumerated every feasible intersection of carry equations in the open simplex, not just signatures sampled at small moduli. For \(q=1,2,3\), respectively, there were **4, 74, 5,073** distinct feasible intersections. Every one had a target retaining all its equalities with quotient order at most **3, 9, 27**, respectively.

To see why that certificate suffices, keep each point’s height in its coset when moving it to the target. Equal carries preserve every realized equality \(d_i-d_j-d_k=d_l-d_u-d_v\), and the ten target points remain distinct. After downward closure and translation, a nontrivial hole family contains \(\{0\}\), so every hole point lies in \(D-D\). The preserved equalities make its image independent of the chosen difference representation and preserve the common placement of each compatible pair. On that common translate the point map is injective, so distinct compatible holes stay distinct. Thus a source family of 1025 would have yielded a target family of 1025.

**Exclusion counts by \((m,q,Q)\).** The last column gives excluded affine representatives at consecutive **target** orders \(Q=q+1,\ldots,3^q\), or \(Q=1\) for \(q=0\). For each **source** order requested in the hypothesis, the labeled exclusion count is exactly \(f\binom{Q-1}{q}\), zero if \(Q\le q\). These source counts total **966,562,117** before transfer and affine deduplication.

| \(m\) | \(q\) | \(f\) | Excluded representatives, in increasing target \(Q\) |
|---:|---:|---:|:---|
| 4 | 2 | 28 | 5, 7, 10, 24, 15, 27, 30 |
| 4 | 3 | 496 | 17, 64, 196, 212, 276, 590, 665, 628, 1065, 648, 830, 1956, 695, 750, 2046, 584, 454, 1594, 470, 500, 1066, 250, 56, 1250 |
| 5 | 1 | 1 | 1, 1 |
| 5 | 2 | 200 | 12, 36, 24, 120, 60, 144, 120 |
| 5 | 3 | 750 | 44, 60, 400, 260, 644, 728, 1024, 780, 2380, 806, 1664, 1868, 1570, 936, 4056, 728, 780, 1986, 936, 624, 2448, 240, 104, 1560 |
| 6 | 1 | 15 | 3, 3 |
| 6 | 2 | 360 | 11, 39, 53, 97, 87, 152, 142 |
| 6 | 3 | 648 | 17, 54, 101, 180, 253, 360, 547, 540, 705, 558, 684, 1302, 638, 648, 1314, 504, 416, 1082, 388, 432, 775, 216, 46, 1080 |
| 7 | 1 | 35 | 4, 4 |
| 7 | 2 | 294 | 12, 36, 36, 120, 45, 144, 120 |
| 7 | 3 | 343 | 16, 25, 132, 70, 214, 234, 432, 250, 778, 259, 448, 789, 507, 300, 1300, 234, 325, 535, 300, 200, 796, 100, 34, 500 |
| 8 | 1 | 28 | 4, 4 |
| 8 | 2 | 64 | 5, 6, 10, 21, 15, 22, 30 |
| 9 | 1 | 9 | 1, 1 |
| 10 | 0 | 1 | 1 |
