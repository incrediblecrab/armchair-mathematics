REPORT:
No adjacent-pair obstruction was found. All **12,400 reduced cubic order-26 graphs** and **521 reduced noncubic order-26 graphs** passed the exact extension test. The smallest optimum was \(7/16\), exceeding the required \(3/8\) by \(1/16\).

| Order-26 class | Exact optimum \(7/16\) | Exact optimum \(1/2\) |
|---|---:|---:|
| Cubic, exhaustive under the stated reductions | 12,212 | 188 |
| Noncubic, two subdivisions on four selected kernels | 519 | 2 |

One edge was chosen per graph, preferring cubic endpoints and edges on the most pentagons. No reduction was imposed on the graph left after deleting its endpoints. The cubic census used duals of simple 15-vertex spherical triangulations of minimum degree four. Optimality was certified by bipartitions in 57 cases, maps to a pentagon in 8,213, and matching rational distribution and integer-weight bounds in 4,130.

**Rebuildable minimum.** Decode graph6 `YpDKA?@?h??PCAA?__??A??K@?_@????K?O????g?G_???D??A@???S_` with zero-based labels; choose edge \((7,17)\). Sample the full-graph independent masks `a8ca89 28526a9 2572460 1521156 128d916` with respective multiplicities \(4,3,3,4,2\) out of 16, where bit \(i\) denotes vertex \(i\). Each endpoint occurs seven times and every core vertex at least six times. Projecting away the endpoints gives
\[
P(A)=P(B)=5/8,\qquad P(A\cup B)=7/8.
\]
Thus **competition for the union is binding**, even though each endpoint separately has ample availability. The pentagon \((7,17,19,18,8)\) proves optimality: any extension giving both endpoints marginal at least \(t\) has expected occupancy on that pentagon at least \(2t+3(3/8)\), and an independent set occupies at most two of its vertices. Hence \(t\le7/16\).

The proposed mechanism is real but too weak to violate the conjecture anywhere in the reduced cubic census. The noncubic search was not exhaustive, so order 26 as a whole remains open here.
