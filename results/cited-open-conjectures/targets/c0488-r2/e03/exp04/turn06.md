REPORT:

**The hypothesis is ruled out.** Exactly 122,660 normalized configurations passed the quartic-rank threshold. In every one, the full space of cubics through the proposed residual set has a positive-dimensional common zero locus. No four of those cubics can cut out 81 distinct points.

| Residual family | Configurations tested | Required quartic rank \(h\) | Passing | Admitting four finite cuts |
|---|---:|---:|---:|---:|
| Two order-17 orbits | 2,234,960 | \(h\le29\) | 5,600 | 0 |
| Two order-17 orbits and a coordinate vertex | 11,174,800 | \(h\le30\) | 115,360 | 0 |
| Five order-7 orbits in characteristic two | 15,815,800 | \(h\le30\) | 1,700 | 0 |

The ranks were computed exactly in character blocks. For the order-17 pair, each block has columns \((1,\zeta^e)\); its rank is the number of distinct phases, capped at two. A vertex adds a row supported on its pure fourth power. Among passing configurations without a vertex, the cubic kernel vanished on a positive-dimensional subtorus in 5,280 cases; in the other 320, too few independent cubics restricted to a coordinate subspace to cut it finitely. With a vertex, the corresponding counts were 98,400 and 16,960.

For order 7, the blocks were row-reduced over \(\mathbf F_4\) after Fourier decomposition over \(\mathbf F_{64}\). Of the 1,700 passing cases, 600 forced a coordinate line and 1,000 had at least 14 points on a diagonal translate of the rational normal quartic. A cubic restricts to degree at most 12 on that curve, so it must vanish identically there.

The remaining 100 cases form one symmetry class. To rebuild it, use weights \((0,1,2,3,4)\), take \(g\) a root of \(g^6+g+1\) over \(\mathbf F_2\), and set \(w=g^{21}\). The five center indices are \(0,9,18,32,41\): an index with four base-three digits \(a,b,c,d\) denotes \([1:w^a:w^b:w^c:w^d]\). All 35 orbit points lie on the curve
\[
[1:t^2:y:t^{-1}:t],\qquad y^3=wt^5+(w+1)t^{-2},\qquad t\ne0.
\]
Their exact cubic and quartic evaluation ranks are **21 and 30**. Cubic restriction to the curve also has rank 21: reducing by the monic relation for \(y^3\) leaves 10 independent Laurent monomials without \(y\), 7 with \(y\), and 4 with \(y^2\). Thus all 14 kernel cubics vanish on the curve, not just on the 35 points.

The sixth allowed tuple is \((1,2,0,0,0)\), giving \(H'_6(3,4)=27+18=45\). Neither proposed complement of size 46 or 47 is realized by this construction. This rules out the tested families, not a counterexample elsewhere.
