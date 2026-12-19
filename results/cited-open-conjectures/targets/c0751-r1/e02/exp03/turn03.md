REPORT:

**No counterexample: all seven planar all-even masks in the specified search are height-rigid.** Every admissible lift has height \(z=ax+by+c\), so the explicit normal \(u=(-a,-b,1)\) gives \(m_S(u)=1\). There was no nonaffine kernel vector to test at cross-product normals.

The exhaustive search tested **4,095**, **2,047**, and **262,143** nonempty even-cardinality doubling-invariant masks for \(n=63,85,127\), respectively. Two exact counts—one using reflected-mask intersections and one directly counting unordered chords by endpoint sum—gave the same seven survivors.

| \(n\) | Orbit mask | \(\lvert I\rvert\) | Monotonically contagious seed | Exact rank \(R(I)\) |
|---:|---:|---:|:---|---:|
| 63 | `0x17de` | 56 | (1, 2, 3) | 53 |
| 63 | `0x1dfe` | 60 | (1, 2, 3) | 57 |
| 85 | `0x262` | 32 | (1, 2, 4) | 29 |
| 85 | `0xc14` | 32 | (3, 6, 11) | 29 |
| 85 | `0xe76` | 64 | (1, 2, 3) | 61 |
| 127 | `0x147e3` | 64 | (0, 1, 4) | 61 |
| 127 | `0x6b81d` | 64 | (0, 3, 5) | 61 |

To reproduce each certificate, order the doubling orbits modulo \(n\) by least member; bit \(j\), starting at zero, retains orbit \(j\). Starting with the listed seed \(U\), add every \(v\in I\setminus U\) for which \(v+t\equiv a+b\pmod n\) with \(t,a,b\in U\) and \(a\ne b\). Each seed reaches its entire mask. The congruence certifies parallel chords, so after subtracting the affine height through the seed, every added height is forced to zero.

The **Paley mask** is `0x147e3`. Its planar counts are exactly \(48\) at the 126 occupied chord normals and \(64\) elsewhere, but its seed closure grows \(3,4,7,17,47,64\). Independently, specializing a primitive \(127\)th root to \(14\bmod 509\) gave a \(61\times61\) rigidity minor of determinant \(289\bmod 509\), certifying full rank after pinning three heights.

This rules out the proposed **admissible-lift** construction for all three polygon orders. It does not rule out lifts that split planar parallel classes, or settle Question 1.1 in general.
