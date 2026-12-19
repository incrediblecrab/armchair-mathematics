REPORT:

**The exact maximum is 0 of 19 heavy arcs with private masks, for both \(a=1\) and \(a=2\).** Every degree-feasible completion is strongly 3-connected, and deleting any one heavy arc preserves strong 3-connectivity. Exactly the 42 light arcs are critical. This rules out the proposed family, not the general \(k=3\) extension.

For each \(a\), the 154 choices of \(|S|\le2\) gave 2,712 ordered nonempty-sided cuts with no light crossing, 2,108 distinct heavy-crossing masks, and 198 inclusion-minimal masks. **The degrees alone force at least two heavy crossings in every one of these cuts.** To certify this, let \(M\) be a minimal mask and \(I\) a subset of the ten heavy-tail rows. Write \(r_i,c_j\) for the required heavy degrees and \(b_j(I,M)\) for the number of allowed arcs from \(I\) into column \(j\) outside \(M\). At most \(\min(c_j,b_j(I,M))\) selected arcs from \(I\) can enter \(j\) outside \(M\). Maximizing the resulting crossing lower bound
\[
\sum_{i\in I}r_i-\sum_j\min(c_j,b_j(I,M))
\]
over all 1,024 row subsets gave bounds \(2,5,6,7,8\) on respectively \(120,6,10,22,40\) minimal masks, identically for both \(a\). Every other mask contains a minimal one. Thus no heavy arc can be a sole crossing; deleting a light arc, by contrast, lowers its tail’s outdegree or its head’s indegree to two.

The maximum is attained, not vacuous. For either light skeleton, one feasible completion has heavy out-neighborhoods of \(y_1,\ldots,y_7\), in order,
\[
\{x_7\}\cup Z,\quad Z,\quad \{x_5,x_6\},\quad \{x_4\},\quad
\{x_3\},\quad \{x_3\},\quad \{x_1\},
\]
and each \(z_i\) sends heavy arcs to \(\{x_1,x_2\}\). Direct reachability checks over all 154 deletion sets independently confirmed strong 3-connectivity and the same 42 critical light arcs and zero critical heavy arcs.
