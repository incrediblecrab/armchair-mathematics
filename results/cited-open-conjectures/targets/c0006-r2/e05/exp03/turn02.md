REPORT:
**No boundary repair works at either \((k,N)=(9,34)\) or \((10,38)\).** In both cases the starting colouring has exactly 0 red \(\mathrm{MC}_k\) and 21 blue ordered \(\mathrm{AP}_5\) copies. With all 120 edges among the first and last eight vertices free and all other edges frozen, the avoidance problem is UNSAT.

For every sorted five-set \(a<b<c<d<e\), I required at least one of \(ae,be,bd,cd\) to be red. For each boundary subset in cyclic order, I forbade its all-red chain exactly when a frozen red return path used the required number of middle vertices. Cycles wholly inside or outside the boundary were checked separately.

The two instances produced different numbers of distinct red clauses (48,212 and 56,220), but after subsumption their CNFs were **identical**: 1,862 red-cycle clauses and 1,744 blue-path clauses, with DIMACS SHA-256 `97e8467dd8c359e0b42f24767b8ab86f0991f81c15a17e6383353f94f0b60ed5`. An independent reverse-unit-propagation check reached a contradiction after 137 verified additions. This excludes all \(2^{120}\) boundary assignments at each size; it does not exclude repairs that change a frozen edge or settle Conjecture 4.13.
