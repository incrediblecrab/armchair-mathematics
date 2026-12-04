REPORT:
No counterexample was found. For \(c=5\) and \(k=6,7,8\), every completed decision search supports the proposed sharp lower bound on the charge of a non-Hamiltonian selection. **The remaining gap is in the independent verification of the cycle-factor ordering, not in the charge calculation.**

| \(k\) | Failure threshold \(T\) | Hall templates checked | Exact binomial mean \(5k\,\mathbb E[w]\) | Hamiltonian fraction guaranteed if the ordering holds |
|---:|---:|---:|---:|---:|
| 6 | 56 | 13,258 | 232540785/4194304 | 2340239/234881024 |
| 7 | 12 | 40,458 | 190942465/16777216 | 10384127/201326592 |
| 8 | 27 | 110,049 | 6394880355/268435456 | 284292319/2415919104 |

**Without a cycle factor**, the minimum charge is exactly \(T\) in all three cases. Integer bounds pruned all but one Hall template per \(k\); integral min-cost flow gave \(T\) on each remaining template. Sharpness has an explicit witness: orient class \(i\) toward classes \(i+1,i+2\pmod 5\), then reverse every arc leaving one vertex. That vertex becomes a sink; all other outdegrees are \(2k\) or \(2k+1\), so the total charge is exactly \(T\). This is not a conjecture counterexample: the orientation is not regular.

**With an ordered cycle factor**, every cut reaches threshold for \(k=7,8\). For \(k=6\), the only surviving subthreshold case is a triangle and a 27-cycle with all 15 compatible backward arcs present. Label the triangle \(0\to1\to2\to0\). In any gap of the 27-cycle ending in class \(b\in\{0,1,2\}\), saturation supplies the arc from the gap’s tail to triangle vertex \(b+1\bmod 3\); the successor constraint forces the arc from that vertex to the gap’s head. Choosing one of five gaps for each \(b\) gives **125 distinct Hamilton cycles**, eliminating the apparent charge-51 exception.

**Ordering certificate status:** all 290 required pair-length types returned UNSAT for incompatible directions, and all 1,137 cyclic-triple types were excluded. Independent reverse-unit-propagation replay verified every triple (203,660 additions) and 144 pair types (2,061,305 additions). For the other 146 pair types, the checker rejected the first proof addition in every final trace. Independently verified pair coverage is therefore 132/145 at order 30, 144/211 at order 35, and 144/290 at order 40.

The evidence favors the conjecture. Accepting the complete SAT decisions, convex averaging gives the positive fractions above for **every \(r\ge k\)**. Under the requested independent-certificate standard, the three reported gaps are not yet certified closed.
