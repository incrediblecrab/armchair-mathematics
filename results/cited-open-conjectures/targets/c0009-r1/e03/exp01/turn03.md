REPORT:

**The height-four hypothesis is false.** No coloring of \(K_{21}\) whose longest blue monotone path has order at most four avoids both a red reflective \(P_7^{\mathrm{alt}}\) and a blue \(C_4^{\mathrm{mon}}\). All 20 feasible ordered rank-size tuples were UNSAT with at most one descent, with at most two, and with no descent restriction.

An independent SAT computation used no rank-size, descent, disjoint-span, or edge-normalization assumptions. It required only that a potential in \(\{1,2,3,4\}\) strictly increase along every forward blue edge. This is equivalent to the height bound: the longest blue path ending at each vertex supplies such a potential. The encoding forbade both red path orientations and every blue monotone four-cycle. Its 753-variable, 20,467-clause instance was UNSAT; a separate solver checked 34,338 proof additions by reverse unit propagation and derived a contradiction.

**The restricted maximum is exactly 20.** The supplied \(K_{20}\) witness has blue height four. Direct enumeration found zero red copies in either orientation over all 77,520 seven-subsets and zero blue cycles over all 4,845 four-subsets. Thus any \(K_{21}\) counterexample at \((7,4)\) must contain a blue monotone path on at least five vertices. This is consistent with the conjectured value \(21\), but does not prove it without the height restriction.
