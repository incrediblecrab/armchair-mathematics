REPORT:

**No counterexample exists for \(k=3,\ n=12,\ p=1\).** The 12 heavy arcs cannot all be critical in one strongly 3-connected completion. The obstruction is simultaneous criticality: individual arcs can have feasible witnesses that are incompatible in a single digraph.

I added the diagonal matching to the bipartite representation. The diagonal edge for \(z\) turns the heavy tree into a unicyclic graph on 13 copies; marking that edge recovers the tree. For each heavy arc \(e\), criticality requires a row set \(A\) and a column set \(B\) with \(|A|+|B|=10\) and \(e\) the sole edge from \(A\) to \(B\): the other two vertices form the separator.

The enumeration found **3,313** unmarked cores. **15,363** choices of core and exceptional head passed the degree and necessary neighborhood checks. Of these, **582** admitted a degree-feasible witness for each required edge separately, for **2,645** possible markings in total. Requiring one shared assignment of the remaining arcs made **all 582 instances UNSAT**, even before requiring a full diagonal matching or checking strong connectivity.

This eliminates the \(p=1\) case only. The \(p=0\) case at order 12 remains unresolved; the computation neither settles the higher-\(k\) analogue nor challenges the quoted \(k=2\) theorem.
