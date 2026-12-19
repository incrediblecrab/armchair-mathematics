REPORT:

**Both masks satisfy the rigidity hypothesis.** Every one-height lift of either mask has an odd plane direction, even when planar parallel classes are allowed to split. Neither mask yields a counterexample; this does not settle Question 1.1 in general.

**Exact rank certificate.** Let \(\zeta=e^{2\pi i/85}\). For each mask, take the vertices \(\zeta^i\) whose indices lie in the doubling orbits modulo 85 of the listed seeds. Subtract the affine height through the three pinned vertices. In both cases the minor uses endpoint-sum rows \(s=0,\ldots,28\) and all 29 unpinned columns in increasing index order.

| Mask | Orbit seeds | Pinned indices | Rank | Minor determinant |
|---|---|---|---:|---:|
| `0x262` | 1, 9, 13, 21 | 1, 2, 4 | 29 | `0xfa` |
| `0xc14` | 3, 7, 29, 37 | 3, 6, 11 | 29 | `0x96` |

The field is \(\mathbb F_2[t]/(t^8+t^4+t^3+t^2+1)\), with byte bit \(k\) encoding the coefficient of \(t^k\). Send \(\zeta\) to \(g=t^3=\texttt{0x08}\), of order 85. To rebuild the minor, set \(j=s-i\bmod 85\). Entry \((s,i)\) is \((g^i+g^j)^{-1}\) if \(j\ne i\) is retained, and zero otherwise.

**Why this covers every split.** If every spatial secant direction has even multiplicity, pair the chords of each direction. Within endpoint-sum class \(s\), each pair equates two slopes \((h_i-h_j)/(\zeta^i-\zeta^j)\). Summing those pairing rows **after reduction** gives exactly row \(s\) of the certificate: subtraction becomes addition, and each chord occurs once. No denominator vanishes. Thus every pinned pairing matrix has rank 29 after reduction, hence also over \(\mathbb Q(\zeta)\). Only coefficients were reduced, not real heights.

Consequently any lift with even secant multiplicities has affine height \(h=ax+by+c\), giving **\(m_S((-a,-b,1))=1\)**. Otherwise some direction \(d\) has odd multiplicity \(b_d\). No three lifted vertices are collinear, so a generic normal in \(d^\perp\) gives **\(m_S=32-b_d\)**, also odd.
