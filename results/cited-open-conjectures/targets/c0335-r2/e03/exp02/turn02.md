REPORT:

**No counterexample in the tested family.** For every \(b=4,\ldots,10\), the complete tree \(C\) had strictly smaller distance spectral radius than every eligible three-edge subdivision. The search covered all 65,236 edge triples, representing 22,976 nonisomorphic rivals of orders \(13,15,\ldots,25\).

| Internal edges subdivided | Nonisomorphic rivals | Order of closest rival | Certified interval for \(\min_T[\rho(T)-\rho(C)]\) |
|---:|---:|---:|---:|
| 1 | 10,220 | 25 | \((2.353006788959,\ 2.353006788963)\) |
| 2 | 9,851 | 13 | \((3.968020897542,\ 3.968020897545)\) |
| 3 | 2,905 | 13 | \((5.218657127991,\ 5.218657127994)\) |

The endpoints are exact rationals. With \(x=D^k\mathbf1\), integer subtree sums gave \(Dx\); the least and greatest ratios \((Dx)_v/x_v\) gave bounds \(L_k\le\rho\le U_k\). The rivals certifying the three upper gap endpoints have short, reproducible separators:

1. **One internal edge, \(n=25\).** Start with a root having three children, each with two children, each of those with two leaves. Pick siblings \(u,v\) at depth two. Subdivide the edge from their parent to \(u\) and both edges from \(v\) to its leaves. Then \(U_2(C)=665819/6343<440065/4121=L_2(T)\).
2. **Two internal edges, \(n=13\).** Start with a three-spoke star and attach two leaves to each spoke endpoint. Subdivide two spokes and one leaf edge at the remaining endpoint. Then \(U_1(C)=79/2<2018/49=L_1(T)\).
3. **Three internal edges, \(n=13\).** Use the same skeleton and subdivide all three spokes. Then \(U_1(C)=79/2<213/5=L_1(T)\).

At **each** of the seven orders, the minimum gap increased strictly from one to two to three internal subdivisions. Spending the vertices on internal cuts rather than fringe growth is therefore ruled out as a counterexample strategy in this range; the general conjecture remains open.
