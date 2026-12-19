REPORT:

**The delayed-diagonal splice is ruled out for \((k,n)=(3,15)\) and profile \((7,8,5,13)\).** Of 7,056 row/column deletion pairs, 4,753 admitted a degree-feasible block \(C\), and 4,677 admitted a completion with one mixed perfect matching. **None** admitted such a matching containing every unmarked entry.

For each row set \(T\) with \(1\le |T|\le12\), the marking criterion was \(|N(T)|=|T|+3\), with the marked entry the sole incidence from \(T\) into its column. Individual witness screening for the fixed high–high entries left 1,299 deletion pairs. Requiring disjoint witness shores at shared high endpoints left just one: delete rows \((1,3,4)\) and columns \((2,5,7)\), indexed from zero.

That pair had 483 degree labelings and 411,174,968 degree-feasible blocks, all admitting a mixed matching before marking. But all 13 high–high entries lie in \(C\), on at most six active high rows and six active high columns. Thirteen edges on at most twelve vertices cannot form the heavy forest required by minimality. Direct tight-set optimization gave a stronger result: among strongly 3-connected contractions for this pair, **at most 2 of the 13 high–high arcs were critical**, and this bound was attained.

One attainer has contracted row masks `(2068,21,25,84,261,2306,16418,28736,3081,13440,21120,808,610,106,9346)`, with bit \(j\) denoting an arc to \(j\). It passed all 121 vertex-deletion checks, but only 42 of its 53 arcs were critical. For example, after deleting \(7\to6\), three internally disjoint detours remain: \(7\to12\to6\), \(7\to13\to6\), and \(7\to14\to1\to2\to3\to6\).

This excludes the specified splice, not the full profile. It supplies no counterexample to the proposed \((3,3)\)-vertex conclusion and does not address the \(k=2\) theorem.
