REPORT:

Every real singleton lift of either tested quadratic-residue base has an odd plane direction. The exact rank certificates exclude all choices of slope pairings, not just lifts that preserve every planar parallelism. This rules out the hypothesis for \(p=31\) and \(p=47\); Question 1.1 remains open in general.

Let \(I=\{0\}\cup\{a^2\bmod p:1\le a<p\}\). Subtract an affine height to pin \(h_0=h_1=h_2=0\); this preserves slope equalities within each parallel chord class. The following minors use columns \(I\setminus\{0,1,2\}\) in increasing order and rows indexed by the indicated sums \(s=i+j\bmod p\).

| \(p\) | Sites | Nonempty classes | Minor rows \(s\) | Field modulus | Determinant |
|---|---:|---|---|---|---|
| 31 | 16 | 30 of 4 chords each | \(1,\ldots,13\) | `0x25` | `0x10` |
| 47 | 24 | 46 of 6 chords each | \(1,\ldots,21\) | `0x8c76ef` | `0x7c2f25` |

To reproduce the minors, interpret bit \(k\) as the coefficient of \(x^k\) over \(\mathbb F_2\). In the field defined by each modulus, \(x\) has order \(p\). For each chord \(i<j\) in class \(s\), add \((x^j+x^i)^{-1}\) to row \(s\) in both endpoint columns, then delete the pinned columns. The displayed determinants are nonzero, giving full pinned ranks **13** and **21**.

The certificate applies to arbitrary **real** heights without reducing the heights modulo two. If every slope in a class occurred evenly, its chords could be paired by equal slope. Write \(b_{ij}=(h_j-h_i)/(\zeta^j-\zeta^i)\), with \(\zeta=e^{2\pi\mathrm i/p}\). For each class, sum the equations \(b_{ij}-b_{kl}=0\) over its chosen pairs. Under \(\zeta\mapsto x\) in characteristic two, the coefficient row becomes exactly the row above, independently of the pairing. No denominator vanishes. Thus the corresponding characteristic-zero determinant is nonzero for **every** pairing choice, forcing the pinned heights to vanish.

Consequently, a non-affine lift has a spatial chord direction of odd multiplicity \(k\). A generic normal perpendicular to it identifies exactly those \(k\) disjoint endpoint pairs, so the paper’s count is \(m_S=|I|-k\), odd. For an affine lift the containing plane’s normal gives \(m_S=1\). No surviving height space requires cross-product tests.
