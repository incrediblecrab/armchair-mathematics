REPORT:

**H1 is excluded in both orders.** Every legal placement of the second point preserves the strict separator \(G(-1/9)<0\), and every resulting dual Chow polynomial has five distinct negative zeros.

| First placement | Mandatory hyperplane for \(z\) | Optional hyperplanes | Attained \(L\) | Certified upper bound on \(\max L\) |
|---|---|---:|---:|---:|
| \(p\) on \(P\) | \(S\) | 296 | −221408 | −211514 |
| \(p\) on \(S\) | \(P\) | 327 | −211031 | −190984 |

With only the mandatory hyperplane selected, both orders give \(G(t)=3464+69552t+99467t^2\) and \(L=-245917\). Every optional hyperplane increases \(L\). Ignoring all conflicts gives \(L=-23618\) in the first order but \(L=50330\) in the reverse order: **only the reverse order could lose the separator, and only by combining incompatible placements.**

An integer certificate already suffices without the stronger rational bounds in the table. Using the additive weights from Theorem 4.9, sort optional hyperplanes by decreasing weight, breaking ties by increasing ground-set bitmask, and put each into the first clique it can join, starting a new clique if necessary. The resulting 82 and 85 cliques have sums of maximum weights 57594 and 77463, respectively. A legal placement uses at most one vertex per clique, giving \(L\le-188323\) and \(L\le-168454\). The rank-four intersection criterion makes these bounds exhaustive, including for nonrepresentable extensions.

Finally, \(A,C>0\) persist from the seed by the gamma-positive deletion formula. Thus \(G\) has one root on each side of \(-1/9\) in \((-\infty,0)\). Each lifts to two distinct negative reciprocal Chow zeros; the fifth is \(-1\). This supports Conjecture 7.3 for the tested family, not a proof in general.
