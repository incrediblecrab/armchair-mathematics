REPORT:
**All three marked-head cases closed: 3 infeasible, 0 timeouts, 0 counterexamples.** The triples were \(\{a_3,a_4,a_5\}\), \(\{a_1,a_3,a_4\}\), and \(\{a_1,a_2,a_3\}\). Each closed after three missing-entrance cuts and six shared-terminal cuts, without forbidding additional mixed witnesses.

The obstruction is that **at most two distinct heavy arcs can have mixed witnesses**. Every mixed witness has \(a_0\in U\), so \(b_0,b_1\notin W\). Its nonempty \(B\cap W\) must contain \(b_2\) or \(b_3\): otherwise deleting \(S\cap B\) leaves no entrance to \(B\cap W\) from outside it.

Fix such a terminal \(t\in\{b_2,b_3\}\). Strong 3-connectivity supplies three internally vertex-disjoint \(a_0\to t\) paths. Together they use at most four \(A\to B\) arcs, since they cannot reuse an arc of \(Q\). Each path starts in \(A\) and ends in \(B\), so together they use **at most one** \(B\to A\) arc. The exact enumeration of ordered crossing signatures gave 24 with zero heavy crossings and 72 with one. Yet for every witness with \(t\in W\), at least one of the three paths avoids its two-vertex separator and must use its sole crossing arc. Thus two distinct heavy arcs cannot use the same terminal.

With only two terminals and at most eight pure-witnessed arcs, at most **10 of the required 11** heavy arcs can be certified. This rules out the specified repeated-tail profile, not the general \(k=3\) degree-pair conclusion.
