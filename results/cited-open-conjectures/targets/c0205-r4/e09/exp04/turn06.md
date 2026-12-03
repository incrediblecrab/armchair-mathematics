REPORT:
No counterexample exists in the tested \(k=3,n=14,r=0\) family. The search excluded all nine profiles up to arc reversal, without assuming that the heavy arcs contain a perfect matching. Here \(r=0\) means that every vertex has either outdegree 3 or indegree 3; a counterexample would require that none has both.

**Reserved perfect matching.** The 10,360 labeled orientations of a three-edge forest on seven matched pairs gave 12 heavy-core types. Seven failed the component bound, three failed leaf-size packing, one had a heavy arc with no possible sole-crossing cut, and the last had incompatible cuts. Thus none admits a completion, for any choice of the three matching light arcs.

**Unrestricted heavy forests.** The table counts heavy forests up to relabeling within \(P\) and \(Q\), after the component bound. Light arcs were required to form a matching only for \(\ell=3\).

| \((p,q,\ell,h)\) | Forest types | Excluded by cut and degree constraints before SAT | Certified UNSAT by SAT |
|---|---:|---:|---:|
| \((7,7,3,10)\) | 251 | 247 | 4 |
| \((7,7,3,11)\) | 155 | 155 | 0 |
| \((7,7,3,12)\) | 20 | 20 | 0 |
| \((7,7,4,11)\) | 155 | 153 | 2 |
| \((7,7,4,12)\) | 20 | 20 | 0 |
| \((7,7,5,12)\) | 20 | 20 | 0 |
| \((6,8,3,11)\) | 113 | 113 | 0 |
| \((6,8,3,12)\) | 12 | 12 | 0 |
| \((6,8,4,12)\) | 12 | 12 | 0 |
| **Total** | **758** | **752** | **6** |

The final computation started from all \(91(2^{12}-2)=372{,}554\) ordered cuts \((X,S,Y)\) with \(|S|=2\) and nonempty sides. For each heavy arc it required a cut on which that arc alone crosses from \(X\) to \(Y\). The six SAT cases were already contradictory without adding any failed-connectivity cuts. Their UNSAT proofs had **8,266 independently checked reverse-unit-propagation steps**; the digest of the encoded instances and proof stream was `6e833aaf2cedb2c495a578d220a84d4347b1b7c91e6ac556a04aa93874c67eab`. A separate labeled-forest count agreed with the orbit weights.

The zero-remainder construction is therefore ruled out, not merely unsuccessful under a search budget. No candidate survived to the 106 deletion checks. The evidence supports a simultaneous \((3,3)\) vertex in this family; it does not settle \(k\ge3\). Under the supplied reductions, the order-14 case left untested is \(r=1,\ (p,q,\ell,h)=(6,7,2,13)\), up to reversal.
