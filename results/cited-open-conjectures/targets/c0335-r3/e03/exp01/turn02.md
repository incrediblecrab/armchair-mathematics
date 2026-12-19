REPORT:
**No counterexample.** Across all 198 parameter triples with \(\Delta=4,\ldots,7\), \(k=2,\ldots,12\), \(0\le r\le\Delta-2\), and \(n=2+k(\Delta-1)-r\), every one of the **3,096,148 nonisomorphic rivals** with exactly \(k\) internal vertices had strictly larger distance spectral radius than the complete tree \(C\).

| \(\Delta\) | Rivals | \((k,r,n)\) at closest rival | Certified interval for \(\rho(T)-\rho(C)\) |
|---:|---:|---:|---:|
| 4 | 31,430 | (11, 2, 33) | [0.147749574399, 0.147749574400] |
| 5 | 178,812 | (12, 2, 48) | [0.107749195542, 0.107749195543] |
| 6 | 692,922 | (12, 2, 60) | [0.071898277348, 0.071898277349] |
| 7 | 2,192,984 | (12, 2, 72) | [0.061990780763, 0.061990780764] |

**Closest rival, explicitly:** Start with a root, its seven children, and six children under each of those seven vertices. Choose four siblings at depth two. Attach \(6,6,6,4\) new leaves to them for \(C\), versus \(6,6,5,5\) for \(T\). Both trees have 72 vertices, maximum degree 7, and 12 internal vertices. Their exact outward-rounded bounds are
\[
279.668919864834\le\rho(C)\le279.668919864835
<279.730910645598\le\rho(T)\le279.730910645599.
\]

The enumeration used every unlabeled \(k\)-vertex core and every feasible deficit assignment up to core automorphism. Grouping leaves by parent gives a distance quotient \(Q\) with the same Perron root as the full distance matrix. For \(x=Q^m\mathbf1\), the minimum and maximum of \((Qx)_i/x_i\) gave rational bounds; \(m\le48\) sufficed throughout, without root isolation. At every tested degree, the closest rival split a deficit of two between siblings rather than concentrating it on one. The gap narrowed as \(\Delta\) increased, but never reversed. This rules out the hypothesis in the tested range, not in general.
