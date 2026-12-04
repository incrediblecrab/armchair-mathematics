REPORT:

No counterexample was found. The odd-clique hypothesis is ruled out for all three proposed tilts, even with arbitrary planar unit vectors in place of the grids.

Let \(H=\sum_{xy}M_{xy}u_xv_y^T\). The table gives the **exact maximum** of \(\langle\operatorname{diag}(d,e),H\rangle\) with all settings on the specified grid. Core tuples were enumerated with repetitions, each auxiliary was maximized independently, and \(\beta_C\) was computed as \(\max_{t\in\{\pm1\}^m}\|Mt\|_1\).

| Matrix | \(R\) | Core multiset pairs | \(\beta_C\) | \(D=(2,1)\) | \(D=(3,1)\) | \(D=(4,3)\) |
|---|---:|---:|---:|---:|---:|---:|
| \(5\times4\) | 65 | 5,618,376 | 6 | \(55858/4225\) | \(79426/4225\) | \(9509/325\) |
| \(9\times7\) | 5 | 496,860 | 12 | \(642/25\) | \(924/25\) | \(1426/25\) |

Relative to \(\beta_C\sqrt{d^2+e^2}\), tilt \((3,1)\) came closest for both matrices: the squared ratios were \(1577122369/1606556250\) and \(5929/6250\), both below one. The largest \(\|H\|_F^2\) among the generated assignments was **exactly \(36\) and \(144\)**, respectively. Equality is reproducible: take every Alice core vector to be \((1,0)\) and every Bob core vector to be \((-1,0)\). All pair differences vanish and \(H=\operatorname{diag}(pq,0)\).

Two exact bounds strengthen the grid result. For **grid cores and unrestricted auxiliaries**, integer square-root bounds on the pair rewards, followed by convex interpolation, certified \(\langle D,H\rangle\le\beta_C\|D\|_F\) for every grid-axis-aligned \(D=\operatorname{diag}(1,t)\), \(0\le t\le1\). For **unrestricted planar cores and auxiliaries**, enclosing the unit disk in rational polygons gave a squared normalized projection strictly below \(9999/10000\) throughout \(1/8\le t\le1\) for \(5\times4\), and \(1/6\le t\le1\) for \(9\times7\).

Thus any planar counterexample from these matrices would need a nonzero singular-value ratio **below \(1/8\)** or **below \(1/6\)**, respectively. The computation does not exclude those remaining tilts with off-grid cores, or rank-three witnesses for \(9\times7\); it does not decide Eq. (20) in general.
