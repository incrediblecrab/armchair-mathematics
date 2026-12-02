REPORT:

**No counterexample.** Every tested whole-bundle model had exact optimum equal to the fixed-ear star size: **16,796 at \(n=13\)** and **58,786 at \(n=14\)**. Full-chord intersections rescued bundle pairs that ear masks alone would reject, but none produced a larger family.

At \(n=13\), for each \(Q\) below, there were 505 outsider ear-mask bundles. In every case, 3,427 pairs with disjoint ear masks were compatible on other chords. An optimal selection \(X\) is explicit: take every outsider bundle whose mask contains ear center 1, corresponding to chord \((0,2)\).

| Star chord of \(Q\) | \(\lvert Q\rvert\) | \(\lvert X\rvert\) | Distinct neighbors \(\lvert N_Q(X)\rvert\) | Maximum net gain over \(Q\) |
|---|---:|---:|---:|---:|
| \((0,3)\) | 9,724 | 11,934 | 4,862 | 7,072 |
| \((0,4)\) | 7,150 | 13,936 | 4,290 | 9,646 |
| \((0,5)\) | 6,006 | 14,651 | 3,861 | 10,790 |
| \((0,6)\) | 5,544 | 14,948 | 3,696 | 11,252 |

For each row, an integer-verified weighted conflict-clique cover bounded the nonfan contribution by 16,794. Thus at most two fans give at most 16,796; conditioning on each of the 156 compatible fan triples bounded every selection with three or more fans by at most 15,480. This also settles the **ear-intersecting case at \(n=13\)**: adding all outsiders with an already selected exact ear mask preserves every required ear intersection.

For the \((2,3)\)-gap-inflated octagon with \(Q\) fixed at \((0,2)\), the exact optimum was 16,796 for each original gap separation \(1,2,3,4\). Using all old-vertex chords and both specified bridges as the trace, the largest of the four verified rational cover bounds was \(563580240692/33554432<16797\).

At \(n=14\), only the empty outsider selection attained 58,786. Of 14,454 admissible nonempty rotation bundles, four tied for the best one-bundle completion, **53,222**; no selection of two or more bundles matched it. One optimal bundle consists of the single outsider with chords
\[
(0,4),(0,12),(1,4),(2,4),(4,6),(4,8),(4,12),(6,8),(8,10),(8,12),(10,12).
\]
It has exactly 5,565 distinct neighbors in the \((0,2)\)-star, giving \(58,786+1-5,565=53,222\).

The tested bundle constructions are ruled out as counterexamples. These bounds do not settle the unrestricted conjecture.
