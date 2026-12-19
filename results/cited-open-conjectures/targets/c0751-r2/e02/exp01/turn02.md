REPORT:

**All six templates are height-rigid.** In each case the exact height-equation rank is \(n-3\), so the space of admissible heights modulo affine heights has dimension zero. There is no noncoplanar lift to test, generic or exceptional.

| Template | Pinned matrix size | Exact rank | \(\det(M^\mathsf{T}M)\bmod 283\) |
|---|---:|---:|---:|
| \(S_8\) | \(16\times5\) | 5 | 210 |
| \(S_{10}\) | \(31\times7\) | 7 | 165 |
| \(S_{14}\) | \(63\times11\) | 11 | 95 |
| \(S_{16}\) | \(84\times13\) | 13 | 158 |
| \(S_{18}\) | \(113\times15\) | 15 | 0; a maximal minor is \(68\bmod 283\) |
| Paley \(p=47\) | \(230\times21\) | 21 | 274 |

To reproduce the certificates, use the grid points in the order listed in §6.2. For Paley, use the regular \(47\)-gon vertices indexed by \(\{t^2\bmod 47:0\le t<47\}\), including index zero, in increasing order. Enumerate pairs \(i<j\) lexicographically and group them by parallel direction, retaining first-encounter order. For a grid secant let \(s_{ij}\) be its first nonzero coordinate difference. For Paley, group by index sum modulo 47 and use the complex chord difference \(s_{ij}=\zeta^{I_j}-\zeta^{I_i}\), where \(\zeta=e^{2\pi i/47}\); ratios of parallel chords are real.

For each group with first pair \((a,b)\), form one row \(s_{ab}(e_j-e_i)-s_{ij}(e_b-e_a)\) for each subsequent pair. Delete the first three columns to obtain \(M\): the first three points are noncollinear, so subtracting a unique affine height pins their heights to zero. For Paley, reduce by \(\zeta\mapsto64\pmod{283}\), valid because \(64\) has order \(47\). A nonzero reduced determinant certifies full column rank before reduction. For \(S_{18}\), the maximal minor uses zero-based rows \(0,1,2,4,5,7,8,9,10,11,12,13,14,15,18\).

**Exact odd-direction witness:** Every admissible height therefore has the form \(h(x,y)=\alpha x+\beta y+\gamma\). For \(u=(-\alpha,-\beta,1)\), the distinct dot products of the lifted points are exactly \(\{\gamma\}\), so \(m_S(u)=1\). This rules out the proposed counterexample in all six templates, but does not settle Question 1.1 in general.
