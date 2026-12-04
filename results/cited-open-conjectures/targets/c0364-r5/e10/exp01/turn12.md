REPORT:

No counterexample at dilation two. For every tested ray, the exact threshold pair was either \((A,B)=(1,1)\) or \((\infty,\infty)\). The all-sizes hive computation also excluded every other threshold pair for seeds and directions with at most five parts **before conjugation**. In particular, whenever \(c(X(t))=3\) in this family, \(c(2X(t))=6\).

The explicit scan paired 208 seeds with 3,787 directions. Of the 787,696 rays, **607,623** reached both thresholds at \(t=1\); **180,073** reached neither threshold for any \(t\ge0\). Infinity was certified by integer infeasibility, not inferred from a search cutoff: after subtracting \(t\) times the direction hive, the union over all \(t\) is obtained by retaining exactly the inequalities on which that hive has zero slack.

The all-sizes check used 133 moves, certified by integer infeasibility to connect every rank-five hive fiber to its lexicographic minimum. This reduced the possible three-point fibers to 87 patterns up to triangle symmetry. Exact slack constraints excluded 34 patterns. On each of the remaining 53, the twice-subdivided hive had **exactly six** integral points for every admissible anchor slack. A separate exact check excluded a finite first unit threshold later than \(t=1\). Once the unit count reaches four, four ordered hives for \(X(t)\) give at least seven distinct pairwise sums for \(2X(t)\).

As a direct tableau check, take \(b=((4,2),(3,2,1,1),(6,3,2,1,1))\) and \(u=((2),(8),(10))\). At \(t=1\), the conjugated triple is
\[
X(1)=((2,2,1^4),(4,2,1^9),(5,3,2,1^{13})).
\]
Independent LR-tableau enumeration gave \((c(X(t)),c(2X(t)))=(3,6)\) at \(t=0,1,2,3\). With the same seed and \(u=((4),(6),(9,1))\), the counts changed from \((3,6)\) at \(t=0\) to \((4,10)\) at \(t=1\), illustrating the other threshold pair.

Thus the proposed \(B<A\) mechanism is ruled out for this rank-five family. The result supports KTT at \(M=2\); it does not establish either stretching law for all \(M\).
