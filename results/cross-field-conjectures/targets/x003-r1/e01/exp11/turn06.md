REPORT:

**No counterexample was found.** Exhausting the connected cyclic covers for \(r=1,\ldots,5\) gave strictly increasing maxima, all below \(3\). A subfamily approaches \(3\) from below with exact product \(3-2^{-r}\). Thus the search supports the conjecture, but does not exclude a counterexample among other covers at \(r\ge6\).

For each sheet count \(N\), the table gives a maximizing character \(q\) in the original column order of \(M\): the lattice is \(\Lambda=\{Mz:q\cdot z\equiv0\pmod N\}\), with covolume \(V=38N\).

| \(N\) | Distinct kernels | Maximizing \(q\) | \(\lambda(\Lambda)\) | \(V\lambda(\Lambda^*)\) | Exact maximum product |
|---:|---:|---|---:|---:|---:|
| 8 | 112 | \((1,4,6)\) | 10 | 73 | \(365/152\) |
| 64 | 7,168 | \((1,37,34)\) | 22 | 304 | \(11/4\) |
| 512 | 458,752 | \((1,27,191)\) | 46 | 1,235 | \(1495/512\) |
| 4,096 | 29,360,128 | \((1,109,3164)\) | 94 | 4,866 | \(114351/38912\) |
| 32,768 | 1,879,048,192 | \((1,9069,2583)\) | 186 | 19,940 | \(463605/155648\) |

These are exhaustive maxima, not sampled records. Normalizing the first odd character entry gives \(7N^2/4\) distinct kernels. For the larger scans, a short primal vector of length \(a\) ruled out a kernel only when the paper’s packing bound \(19b^3\le108V^2\), with \(b=V\lambda(\Lambda^*)\), put \(ab\) below the retained threshold. The remaining minima were computed by exact integer coefficient-box enumeration on a basis and its cofactor basis.

**Explicit near-equality family.** Let \(s=2^r\), \(N=s^3\), and \(q=(1,s^2,-s^2+s-1)\bmod N\). For every \(r\ge3\), the exact systoles are
\[
\lambda(\Lambda)=6s-2,\qquad \lambda(\Lambda^*)=\frac{1}{2s},
\qquad \lambda(\Lambda)\lambda(\Lambda^*)=3-\frac1s.
\]
A primal witness is \((3s-2,-2s-2,s-2)\); a dual witness is \((s^2+10s,\,7s^2-6s,\,11s^2-4s)/(38s^3)\). In the basis formed by the primal witness, \(s(1,3,-2)\), and \((1-2s,s-1,3s+4)\), and in its cofactor basis, Cramer’s rule confines every potentially shorter vector to coefficients in \(\{-1,0,1\}^3\). Checking the 13 nonzero sign pairs by polynomial inequalities in \(s-7\) certified both minima uniformly.

For all 14,112 nilpotent integer shifts \(C\) with entries in \([-4,4]\) and rank two modulo two, the covers with basis \(M(sI+C)\) also satisfy product \(\le 3-1/s\) for every \(s=2^r\ge64\). The displayed family attains that envelope. This rules out the bounded-shift subfamily as a source of counterexamples, not the full cyclic-cover family.
