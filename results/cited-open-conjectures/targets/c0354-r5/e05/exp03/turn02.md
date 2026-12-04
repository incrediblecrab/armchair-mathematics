REPORT:
**No counterexample.** At \((n,p,q)=(24,2,2)\), the largest union of whole types containing a \((0,2,2,2)\) orbit has **2,172,820 sets**. This is **342,576 below** the best product, \(1586^2=2,515,396\), attained at the \(12+12\) split.

| Forced \(Y\)-rank of the \((0,2,2,2)\) orbit | Exact maximum cardinality |
|---|---:|
| \(0\)–\(5\) | 2,172,820 |
| \(6\) | 1,739,596 |
| \(7\)–\(12\) | 2,001,532 |

**Rebuilding the maximizer.** Start with the balanced product \(|F\cap X|\ge7,\ |F\cap Y|\le5\). On the four triples in \(X\), remove the sorted occupancy type \((1,1,2,3)\) and add \((0,2,2,2)\), keeping the \(Y\) condition unchanged. The new traces intersect one another in at least two points. Of the original traces, exactly the removed type can intersect a new trace in fewer than two points. The \(Y\) condition guarantees two common omissions. The exchange removes \(12\cdot3^3=324\) traces and adds \(4\cdot3^3=108\), giving \((1586-324+108)\cdot1586=2,172,820\).

**Optimality certificate.** The exact pair test left 206 self-compatible types. Of these, 13 are seed ranks and 13 conflict with every seed. The other 180 split into two internally compatible groups of 90, so conflicts between eligible nonseed types form a bipartite graph. Each type accepts an interval of seed ranks; hence an optimum can fill every seed rank between its two extremes. For all 91 nonempty intervals, an integer flow certified the minimum weight that had to be deleted, and a compatible selection attained the matching upper bound. Only the interval \([0,5]\) attained the overall maximum. This rules out the proposed four-triple construction, not the general conjecture.
