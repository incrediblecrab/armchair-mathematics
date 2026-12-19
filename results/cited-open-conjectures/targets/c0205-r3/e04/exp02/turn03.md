REPORT:

**The 15-vertex host is ruled out for \(k=3\).** A 57-arc subdigraph with no \((3,3)\) vertex passed all 121 deletion checks. But requiring every selected arc incident with the three private vertices of the \((+++)\) cap to be critical was already UNSAT. Criticality in the other two caps and on the central arcs was not needed.

An independent enumeration identified the obstruction. Label the central parts \((0,1),(2,3),(4,5)\), and let private vertices \(6,7,8\) be opposite face vertices \(0,2,4\), respectively. Of the 155 labeled patterns with at most one missing direction per private vertex, 16 passed the private-to-private criticality screen. Only four of those permitted strong 3-connectivity even with every exterior arc available. Their omitted arcs were
\[
\{0\to7,\;2\to8,\;4\to6\},\qquad
\{0\to8,\;2\to6,\;4\to7\},
\]
or the reversal of either set.

In each displayed pattern, all six private-to-face arcs are present. For each such arc, the computation tested whether its head could have indegree at least four while the arc was the sole crossing of a witness cut. It fixed the private pattern, removed every competing crossing, and allowed every other host arc. **Zero of 24 arc tests** across the four patterns, including reversals, admitted a strongly 3-connected completion with the arc heavy and critical.

Thus in either displayed pattern every face vertex must have indegree three. Two incoming arcs already come from private vertices; deleting the other two face vertices shows that the third must come from outside the cap. Consequently no face-to-face arc is present. Vertex \(4\) can then send only to its one retained private out-neighbor and its two exterior neighbors \(1,3\). Strong 3-connectivity forces its outdegree to be exactly three. Reversal gives the same \((3,3)\) obstruction in the other two patterns.

There is no counterexample on this host. The computation does not settle the general \(k=3\) analogue.
