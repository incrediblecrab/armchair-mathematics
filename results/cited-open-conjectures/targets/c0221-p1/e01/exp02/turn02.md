REPORT:

**No counterexample in either bidegree.** For \(G(2,1,4)\) with two rows and all four column totals odd, the harmonic dimensions at \(q=0\), \(q=1\), and formal \(q\) agree exactly. The mixed-derivative paths constrain the boundary coefficients, but they impose no additional rank loss under deformation.

| Bidegree | Boundary coefficients | Dimension after all order-2 equations | Reduced rank at \(0,1,\mathrm{formal}\) | Harmonic dimension at \(0,1,\mathrm{formal}\) |
|---|---:|---:|---:|---:|
| \((5,5)\) | 144 | 78 | \(125,125,125\) | \(19,19,19\) |
| \((6,6)\) | 276 | 132 | \(266,266,266\) | \(10,10,10\) |

I normalized the odd-total divided powers so that each order-2 lowering has coefficient \(1\). I reconstructed each higher last-column coefficient from one order-2 path, then imposed **every** order-2 equation, including the competing paths to \((2,1)\), and every feasible equation of orders \(4,6,8\).

The formal ranks are certified, not inferred from the tie at \(0\) and \(1\). After clearing denominators, the higher-order matrix entries have degree at most \(e=1\) for \((5,5)\) and \(e=2\) for \((6,6)\). In each symmetry block with observed rank \(r\) below its column count, exact elimination gave rank \(r\) at every integer from \(0\) through \(e(r+1)\). Thus every \((r+1)\)-minor has more roots than its degree and vanishes identically; rank \(r\) at zero supplies the matching lower bound.

This rules out the proposed boundary incompatibility as a counterexample in these two sectors. It does not settle Conjecture 1.1 elsewhere.
