REPORT:

**The midpoint-dip hypothesis is ruled out.** For every \(t\ge2\) in the family \((a,b,c,d)=(3,4,3t,4t)\), the Gaussian difference has nonnegative gain at every rank \(k=6t-h\) with \(0\le h\le12\) and \(k\ge1\). At \(h=1\), both Gaussians have gain exactly zero for every \(t\): the plateau persists but never becomes a drop.

Let \(F(t,h)=D_k-D_{k-1}\), where \(D_k\) is the coefficient of \(q^k\) in the stated difference. For \(2\le t\le7\), direct expansion of the defining products gave minimum gain zero in all six cases (77 ranks total). For \(t=2\), the zero offsets were \(1,3,5,7,9,10,11\); for \(3\le t\le7\), only \(h=1\) gave zero.

For \(t\ge8\), the exact certificate is \(F(e+2j,h)=F(e,h)+j\,s_h\) for \(e\in\{8,9\}\) and \(j\ge0\):

| \(h\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(F(8,h)\) | 4 | 0 | 7 | 3 | 10 | 6 | 12 | 8 | 14 | 10 | 15 | 11 | 16 |
| \(F(9,h)\) | 4 | 0 | 8 | 4 | 11 | 7 | 14 | 10 | 16 | 12 | 18 | 14 | 19 |
| \(s_h\) | 1 | 0 | 2 | 1 | 3 | 2 | 4 | 3 | 5 | 4 | 6 | 5 | 7 |

The table certifies the infinite range, not just the sampled values. In the product formula for the gain, all \(H_3,H_4\) arguments are nonnegative for \(t\ge8\). Their generating functions have poles only at twelfth roots of unity, of multiplicity at most three. Hence \(F(t,h)\) has degree at most two on each residue class of \(t\bmod12\). For each \(h\) and each \(b=8,\ldots,19\), the three exact values at \(t=b,b+12,b+24\) matched the displayed affine formula, determining it on all 156 rays. Every intercept and slope is nonnegative. This excludes the proposed counterexample throughout the window without asserting the full statement outside it.
