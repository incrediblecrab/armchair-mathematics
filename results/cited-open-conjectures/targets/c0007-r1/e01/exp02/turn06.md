REPORT:

**No counterexample exists in the tested family.** For bandwidth 10 and each period \(p\in\{7,8\}\), the exact minimum blue independence number among blue-\(\mathrm{AP}_4\)-free masks is **8 on 25 vertices** and **9 on 29 vertices**. The SAT searches were UNSAT at thresholds 7 and 8, respectively. Thus every such mask has the red clique required by the conjecture.

These masks attain both minima. Direct enumeration found zero blue quadruples \(a<b<c<d\) with \(ad,bd,bc\) blue in all four cases. An independent include/exclude count gave:

| Period | Row masks | Red \(K_8\) on 25 vertices | Red \(K_9\) on 29 vertices |
|---|---|---:|---:|
| 7 | `35,7,8,3,1,1,0` | 2,000 | 10,000 |
| 8 | `5,2,47,1,24,3,1,2` | 652 | 2,200 |

There were no larger red cliques in any case. To reconstruct a colouring, number vertices from zero: edge \((i,i+s)\) is blue exactly when \(1\le s\le10\) and bit \(s-1\) of row \(i\bmod p\) is set.

**The period-7 mask also proves the conjectured lower bound for every \(k\) at \(\ell=4\).** It consists of seven-vertex blocks with all edges between blocks red. Each block has red clique number 2, and its first three vertices form a blue triangle. For \(k=2q+1\), take \(q\) full blocks; for \(k=2q\), take \(q-1\) full blocks followed by that triangle. In both cases the colouring has \(\lceil7k/2\rceil-4\) vertices, red clique number exactly \(k-1\), and no blue \(\mathrm{AP}_4\). Hence \(R_{\mathrm{ord}}(K_k,\mathrm{AP}_4)\ge\lceil7k/2\rceil-3\). The restricted UNSAT results do not prove the matching unrestricted upper bound.
