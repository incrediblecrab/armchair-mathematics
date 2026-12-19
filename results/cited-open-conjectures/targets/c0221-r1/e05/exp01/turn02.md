REPORT:

The hypothesis is **ruled out**. For \(G(3,4)\), ordered column residues \((0,0,1,2)\), and multidegree \((6,6)\), all 18 classical harmonics lift to formal \(q\): 6 in the symmetric \((12)\)-sector and 12 in the antisymmetric sector. None is already a constant lift except zero: \(L\) is injective on both classical kernels.

| \((12)\)-sector | Pencil shape | Exact rank at \(q=0\) | Rank at \(q=1\bmod 65537\) | Dimensions of \(K+TK+\cdots+T^iK\) through stabilization |
|---|---:|---:|---:|---|
| \(+\) | \(229\times153\) | 147 | 147 | \(6,12,18,23,26,27\) |
| \(-\) | \(146\times123\) | 111 | 111 | \(12,24,34,39,42,43,44\) |

**Exact certificate.** I stacked orders \(3,6,9\) in divided powers, using coefficient \(1+q|B_j|\) for lowering column \(B_j+\mathbf d\) to \(B_j\). No higher order can act: the residual column totals must sum to at least \(0+0+1+2=3\). To reproduce the pivots, use lexicographic source labels with the first two columns in increasing order, allowing equality only in the \(+\) sector. Order rows by \((|\mathbf d|,d_1,B)\) with the same convention. Scan columns of \(C\) left to right modulo 65537, swapping the first available nonzero row into each pivot position and eliminating below. In pivot order the classical minors have determinants \(20482\) and \(65529\) modulo 65537, respectively.

For those pivot rows \(R\) and columns \(J\), set \(T[J,:]=C[R,J]^{-1}L[R,:]\), zero elsewhere. With \(K=\ker_{\mathbb Q}C\), exact rational arithmetic gives \(TV\subseteq V\) and \((L-CT)V=0\) on each stabilized space \(V\) in the table. Thus \(C+qL=C(I+qT)\) on \(V\), and every \(k\in K\) has the lift \((I+qT)^{-1}k\), regular at \(q=0\) with value \(k\). The nonzero classical minors preclude any larger formal kernel. This settles the tested block, not Conjecture 1.1 in general.
