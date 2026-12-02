REPORT:

**The Suzuki action on 1,782 vertices is not a counterexample.** Exactly \(D=218,963,130,880\) of the \(448,345,497,600\) elements are derangements, giving
\[
\delta=\frac{6,579,421}{13,471,920}\approx 0.4884,
\qquad 325D-89|\mathrm{Suz}|=31,260,268,249,600>0.
\]
Order 11 contributes \(40,758,681,600\) derangements; all other orders contribute \(178,204,449,280\). In fact, orders \(11,18,20,24\) alone contribute \(1/11+1/9+1/20+1/24=1163/3960>89/325\).

The table gives all **17 zero classes**. For orders that also contain vertex fixers, the class label is the order together with the exact character values \((\chi_{780},\chi_{1001})\), rather than an unverified ATLAS letter. Each two-class row is an inverse pair. Every row satisfies \(1+\chi_{780}+\chi_{1001}=0\).

| Order or ATLAS label | \((\chi_{780},\chi_{1001})\) | Classes | Size of each class |
|---|---:|---:|---:|
| 3 | \((-3,2)\) | 1 | 12,812,800 |
| 4 | \((0,-1)\) | 1 | 1,556,755,200 |
| 6 | \((-3,2)\) | 1 | 1,037,836,800 |
| 6 | \((3,-4)\) | 2 | 345,945,600 |
| 8 | \((0,-1)\) | 1 | 14,010,796,800 |
| 9A, 9B | \((0,-1)\) | 2 | 8,302,694,400 |
| 11A | \((-1,0)\) | 1 | 40,758,681,600 |
| 12 | \((0,-1)\) | 1 | 12,454,041,600 |
| 12 | \((-1,0)\) | 1 | 18,681,062,400 |
| 12 | \((1,-2)\) | 1 | 6,227,020,800 |
| 14A | \((-1,0)\) | 1 | 16,012,339,200 |
| 18A, 18B | \((0,-1)\) | 2 | 24,908,083,200 |
| 20A | \((-2,1)\) | 1 | 22,417,274,880 |
| 24A | \((1,-2)\) | 1 | 18,681,062,400 |

**Completeness certificate.** Fixed points were counted on all \(1+416+1365\) vertices, not just the neighbors. The class sizes were computed from centralizer orders. Independently, the census of all 32 conjugacy classes of \(H=G_2(4)\) gave the same total: if \(F(h)\) is the number of fixed vertices, counting each vertex-fixing element with weight \(1/F(h)\) gives
\[
1-\delta=\sum_{[h]_H}\frac{1}{|C_H(h)|F(h)}.
\]
Thus completeness does not depend on sampling every derangement class. This rules out the proposed action, not the possibility of a counterexample elsewhere.
