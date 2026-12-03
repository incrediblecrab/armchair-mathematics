REPORT:

**No counterexample in the tested sector.** For \(G(3,4)\), ordered residues \((0,0,1,2)\), and \(N=9,12,15,18\), the classical and formal multiplicities agree for every partition with three or four parts, separately for both signs of \((12)\). Only three of the 320 sign blocks have positive classical multiplicity; all three survive formally. The proposed loss-of-multiplicity hypothesis is dead in this sector, not a disproof or proof of the global conjecture.

| \(N\) | Sign blocks (nonempty) | Total columns | Sum of classical ranks | Sum of formal nullities | Product of classical pivot minors mod \(65537\) |
|---:|---:|---:|---:|---:|---:|
| 9 | 26 (20) | 60 | 57 | 3 | 61172 |
| 12 | 54 (48) | 379 | 378 | 1 | 15611 |
| 15 | 92 (86) | 1669 | 1669 | 0 | 20370 |
| 18 | 148 (142) | 5767 | 5767 | 0 | 4780 |

**Exact certificates for the three survivors.** All have negative swap sign. Write \(M(q)\) for the stacked pencil, \(R\) for the classical rank, and \(C(q)\) for the minor on the indicated zero-based rows and the first \(R\) columns, in the displayed order.

| \(\lambda\) | Size; \(R\) | Pivot rows | \(\det C(0)\bmod 65537\) | \(\det C(q)/\det C(0)\) | Common nullity |
|---|---|---|---:|---|---:|
| \((7,1,1)\) | \(9\times5;\ 3\) | 3,4,5 | 36906 | \((1+q)(1+2q)(1+3q)\) | 2 |
| \((6,2,1)\) | \(16\times7;\ 6\) | 4,5,6,8,7,9 | 65033 | \((1+q)^2(1+2q)(1+3q)\) | 1 |
| \((10,1,1)\) | \(36\times13;\ 12\) | 6,8,7,11,12,10,9,13,14,15,16,17 | 48366 | \((1+q)^2(1+2q)^2(2+7q)/2\) | 1 |

The screens at \(q=1,2\) both returned ranks \(3,6,12\), respectively. **Equality does not rely on those ties.** For pivot rows \(I\), pivot columns \(J\), and remaining columns \(F\), I solved \(C(q)X=-M_{I,F}(q)\) exactly and checked
\[
M_{:,J}(q)X+M_{:,F}(q)=0
\]
on **every row**, after clearing denominators. The denominators are nonzero at zero, and the free coordinates form an identity matrix. This certifies the listed nullities over both \(\mathbb Q\) and \(\mathbb Q(q)\). Every other block has a full-column-rank minor already at zero.

**Rebuild convention.** Use interlacing Gelfand–Tsetlin patterns in \(S_\lambda(\mathbb Q^5)\), padding \(\lambda\) with zeros. Select source weights \((3k_1,3k_2,1+3k_3,2+3k_4,0)\), and order patterns lexicographically from their shortest row upward. For bottom rows \((x),(u,v)\), let \(t'\) replace \(x\) by \(u+v-x\). For \(t<t'\) use the sign-\(s\) column
\[
e_t+s(-1)^v\frac{(u-x)!}{(x-v)!}e_{t'};
\]
retain a fixed pattern only for \(s=(-1)^v\).

For pattern entries \(t_{ki}\), put \(l_{ki}=t_{ki}-i\). The coefficient for \(E_{k+1,k}\) to lower entry \(i\) of row \(k\) is \(\prod_h(l_{ki}-l_{k-1,h})/\prod_{h\ne i}(l_{ki}-l_{kh})\); omit invalid patterns. Form \(E_{5j}\) by commutators and stack \(\sum_j(1+qE_{jj})E_{5j}^{d}\) for \(d=3,6,\ldots,N\). The fifth weight records \(d\), so distinct orders never share an output pattern. Sort the output patterns reached by the unsigned orbit members in the same lexicographic order. For the aggregate minors, scan columns left to right modulo \(65537\), swapping the first available nonzero pivot row into place.
