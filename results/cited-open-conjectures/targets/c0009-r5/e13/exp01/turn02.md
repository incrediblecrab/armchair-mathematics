REPORT:

**All 55 branches were certified UNSAT; none timed out.** Together with the earlier checked exclusion when either inner interval is entirely red, this rules out the two-red-ends hypothesis: any avoiding \(K_{28}\) at \((a,b)=(9,4)\) must have a blue edge in \([0,6]\) or \([21,27]\).

The first-blue edge lists, indexed from 0 to 9, were:
- **Left:** \((7,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11),(9,10),(9,11),(10,11)\).
- **Right:** \((19,20),(18,20),(17,20),(16,20),(18,19),(17,19),(16,19),(17,18),(16,18),(16,17)\).

Each branch fixed the indexed edges blue and only their predecessors in each list red. Reflection exchanges the lists, so the 55 pairs \(i\le j\) cover all 100 ordered pairs. The common encoding had 4,606 variables, 42 end-clique units, 10,556 cycle clauses, 8,540 interval-path clauses, and 840 direct clauses testing both path orientations on each end clique plus two outside vertices.

An independent reverse-unit-propagation checker verified all 55 refutations through the empty clause: **635,762 clause additions** in total. The shortest proof had 3,282 additions at \((9,9)\), where the most edges were fixed; the longest had 28,333 at \((2,3)\).

**No counterexample was found.** The known avoiding \(K_{27}\) gives \(R_{\mathrm{ref}}\ge 28\), consistent with the conjectured value. The restricted exclusion does not prove \(R_{\mathrm{ref}}\le 28\).
