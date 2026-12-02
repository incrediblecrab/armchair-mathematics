REPORT:

**The hypothesis holds for all five masks.** Every real one-height lift with even multiplicity in every spatial secant direction is affine, even when planar parallel classes split. Thus none of these lifts is a counterexample. This supports a positive answer to Question 1.1 in the tested family, not in general.

| \(n\) | Mask | Pinned vertices | Aggregate rank / unpinned columns | Nonzero minor | Pinned parity solutions |
|---:|---|---|---:|---:|---|
| 63 | `0x17de` | 1, 2, 3 | 45 / 53 | `0x35` | zero only, after branching |
| 63 | `0x1dfe` | 1, 2, 3 | 53 / 57 | `0x35` | zero only, after branching |
| 85 | `0xe76` | 1, 2, 3 | 61 / 61 | `0x49` | zero only, by rank |
| 127 | `0x147e3` | 0, 1, 4 | 61 / 61 | `0x04` | zero only, by rank |
| 127 | `0x6b81d` | 0, 3, 5 | 61 / 61 | `0x44` | zero only, by rank |

**Rank certificate.** Order doubling orbits by least member, bit zero first. For each endpoint sum \(s\) and unpinned vertex \(i\), put \(j=s-i\bmod n\). The aggregate entry is \(1/(g^i+g^j)\) if \(j\ne i\) is retained, and zero otherwise. For \(n=63,85,127\), respectively, the field moduli are `0x43`, `0x11d`, `0x83` in binary polynomial notation, with \(g=t,t^3,t\). Each listed rank was unchanged across all primitive \(n\)-th roots. The displayed rank-\(r\) minors use the first \(r\) unpinned columns in increasing order and rows \(0,\ldots,r-1\), except at \(n=127\), where they use rows \(1,\ldots,61\).

**Deficient kernels.** Within each class I restricted the slope forms to the current kernel and canceled identical forms in pairs. A remaining form must equal another remaining form on any solution, so branching on its possible partners is exhaustive. For `0x17de`, the numbers of distinct subspaces visited in dimensions \(8\) down to \(1\) were **1, 22, 461, 6718, 1, 23, 471, 6678**. For `0x1dfe`, in dimensions \(4\) down to \(1\), they were **1, 26, 473, 9**. No positive-dimensional subspace passed. On each terminal line, a class still had distinct uncanceled forms, which take distinct values at every nonzero point of that line.

**Why this excludes real lifts.** Subtract the affine height through the three pins. Even spatial multiplicities would pair chords of equal slope within each endpoint-sum class. Reducing the *pairing matrix*, not the heights, via \(\zeta_n\mapsto g\) preserves every chord denominator. Its paired rows sum within each class to the aggregate row, and every vector in its kernel must pass the slope-parity test. The computations therefore force every pinned pairing matrix to have full column rank after reduction, hence also in characteristic zero.

For an affine lift \(h=ax+by+c\), the paper’s definition gives \(m_S(-a,-b,1)=1\). For any nonaffine lift, some spatial direction \(d\) has an odd chord count \(b_d\). No three lifted vertices are collinear, so a normal perpendicular to \(d\) and to no other secant direction gives exactly \(m_S=|S|-b_d\), which is odd.
