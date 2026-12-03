REPORT:

**No counterexample. The unequal-column-weight hypothesis is ruled out for the entire specified family.** For every \(4\le r_j<m\), the ordered-residue block of weight \((\sum_j r_j+mt-4,2,2)\) has the same classical and formal-\(q\) harmonic dimension for every \(t\ge0\). The four unequal-weight screens modulo \(65537\) showed no gain; a separate relation count certifies equality, rather than inferring it from those samples.

| \(t\) | Classical and formal rank | Harmonic dimension | \(Q\) | \(K\) | \(B\) |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 225 | 0 | 0 | 0 |
| 1 | 441 | 684 | 441 | 225 | 216 |
| 2 | 2352 | 1023 | 2175 | 1173 | 1002 |
| 3 | 6882 | 993 | 5844 | 3462 | 2382 |
| 4 | 15069 | 681 | 11279 | 7460 | 3819 |
| 5 | 27974 | 376 | 17229 | 12655 | 4574 |
| 6 | 47082 | 168 | 21760 | 17428 | 4332 |
| 7 | 74189 | 61 | 23106 | 19792 | 3314 |
| 8 | 111353 | 22 | 20752 | 18749 | 2003 |
| 9 | 160869 | 6 | 15676 | 14782 | 894 |
| 10 | 225224 | 1 | 9770 | 9546 | 224 |

**Rank certificate.** Write \(z_j\) for a residue-level increment and \(y_j,w_j\) for the light exponents. At \(q=0\) the transpose slot \(a=(k,h,s)\) multiplies by \(C_a=\sum_j z_j^k y_j^h w_j^s\). Center the light variables at column 5 and split off the two free translation variables. In each remaining light bidegree, mark the raised column before summing: the marked image \(M\) retains the five contributions separately. Reduce by \(P=(p_1,\ldots,p_5)\), where \(p_i=\sum_jz_j^i\).

Here \(Q=\dim(M/PM)\) is an exact basis count. To obtain it, encode a slot by \(Z^{k-1}Y^hV^s\); its \(j\)-th mark evaluates at \((z_j,y_j,w_j)\) and multiplies by \(z_j\). For each monomial in \(Y-y_j,V-w_j\), let \(L\) consist of columns absent from that monomial. The marked kernel on its coefficient is divisibility by \(\prod_{j\in L}(Z-z_j)\). Thus the quotient uses \(Z\)-exponents below \(|L|\) and, modulo \(P\), Artin exponents \(0\le u_j<j\).

Modulo \(65537\), \(B\) is the computed rank of the image in the target modulo \(P\), and \(K\) is the independent rank contributed to the kernel by pure-slot multiples and mixed Koszul relations. Both are lower bounds over \(\mathbb Q\). **\(K+B=Q\) in every centered block**, so both bounds are exact. For example, at \((t,b,c)=(4,2,2)\), \(5435=3539+1896\). The image pivot minor is \(31018\); the four relation-sector pivot minors, of orders \(1018,883,883,755\), are \(44466,29318,55918,56838\), respectively, modulo \(65537\).

**Why this certifies formal \(q\).** Modulo Koszul relations, a source multiple \(p_i e_a f\) equals the pure-slot term \(e_{i,0,0}C_a f\). Relations among the five pure slots are themselves Koszul because the \(p_i\) form a regular sequence. Thus the exact count leaves only marked-kernel and Koszul relations to lift. A marked-kernel relation lifts by dividing each source coefficient at \(z^u\) by \(\prod_j(1+q(r_j+mu_j))\): at each fixed output and mark, the uncancelled denominator depends only on the other four columns. A Koszul relation lifts by the transpose commutator \([U_a,U_b]=qm(l-k)U_{a+b}\), where \(k,l\) are the two level increments. Both lifts specialize to the original relations, so no classical relation is lost.

For \(t>10\) the classical pure slots already fill the target, since the top Artin degree is \(0+1+2+3+4=10\); specialization then gives full formal rank as well. This closes the tested residue blocks, not Conjecture 1.1 in general.
