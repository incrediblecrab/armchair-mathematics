REPORT:

**No counterexample occurs in the two-leaf deletion family.** Deleting siblings gives the smallest distance spectral radius; deleting cousins gives the next smallest. The radius strictly increases as the last common ancestor of the deleted leaves moves toward the root. All 366 exact comparisons agreed with this ordering, and the sign has an all-height certificate.

Let \(N=3\cdot2^h-2\) be the order before deletion. Number the leaves consecutively from zero. Delete leaves \(0,1\) for \(C\), and leaves \(0,2^{h-1-\ell}\) for \(T_\ell\). Both trees have \(N-2\) vertices and maximum degree three. For \(h=3,\ell=1\), direct shortest-path distance matrices give
\[
\begin{aligned}
\det(149I-2D_C)&=87700752578133122463148829310993389881365,\\
\det(149I-2D_{T_1})&=-184379167366496950780017039219734826351675.
\end{aligned}
\]
Thus **\(\rho(C)<149/2<\rho(T_1)\)**: a tree distance matrix has only one positive eigenvalue.

Exact componentwise bounds \(\min_i(Dx)_i/x_i\le\rho\le\max_i(Dx)_i/x_i\), with positive integer \(x\), gave these rational enclosures for \(N[\rho(T_\ell)-\rho(C)]/(h-1-\ell)\):

| Height \(h\) | Cousins, \(\ell=h-2\) | Different root branches, \(\ell=0\) |
|---:|---:|---:|
| 8 | [4.60659143, 4.60659145] | [4.42831853, 4.42831855] |
| 32 | [4.13063998, 4.13064000] | [4.12200633, 4.12200634] |
| 256 | [4.01571168, 4.01571170] | [4.01558810, 4.01558811] |

**Why the sign cannot reverse.** For the full ball \(F\), put \(R=(zI-D_F)^{-1}\) and \(g_\ell(z)=w^\top Rw\), where \(w=(e_u+e_v)/\sqrt2\) for the deleted pair. On \(0<z<\rho(F)\), \(g_\ell'(z)=-\|Rw\|^2<0\). Its zero is the radius after deletion: extending the pruned tree’s Perron vector by zeros gives a vector that \(zI-D_F\) maps to a nonzero multiple of \(w\), by the symmetry exchanging the holes.

Write \(\mu=2/z\), \(t_h=(1+\mu)^{-1}\), and \(t_j=(3+\mu-2t_{j+1})^{-1}\). Eliminating children in the root-grounded Laplacian gives the exact difference
\[
g_\ell(z)-g_{h-1}(z)
=\frac{2}{z^2}\sum_{j=\ell+1}^{h-1}t_j\prod_{k=j+1}^{h}t_k^2.
\]
Indeed, on a leaf difference \(e_u-e_v\), the tree identity \(LD_F=(2-\deg)\mathbf1^\top-2I\) reduces the resolvent calculation to the grounded Laplacian shifted by \(\mu I\). Each common ancestor contributes the displayed product. Every term is positive: decreasing \(\ell\) adds a term, so the zero moves strictly right. Independent characteristic-polynomial calculations verified every adjacent-separation identity at \(h=2,3,4\).

The shrinking cousin gap is consistent with \(4/N\), not a reversal. This rules out the proposed counterexample mechanism, not counterexamples among other trees.
