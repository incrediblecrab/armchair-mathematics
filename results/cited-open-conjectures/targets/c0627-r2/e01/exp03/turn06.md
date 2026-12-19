REPORT:

**No counterexample.** For every \(q=3^n\ge27\), both rank-five perturbation families tested contain a \(5q\)-term zero sum at the conjectured threshold \(10q-5\). This rules out the proposed obstruction, not counterexamples to Conjecture 1.1 in other families.

**Two diagonals.** Rounding capacities down in units of \(q/3\) gave a witness in 4,912 of 5,096 capacity boxes. Refining the 184 misses in units of \(q/9\) gave witnesses in 41,758 of 41,769 boxes. These are exact certificates: multiplying the selected grid counts by the grid unit gives length \(5q\) and coordinate sums divisible by \(q\).

All 11 remaining boxes had \(c,d<q/9\), and one construction covers them. Write \(E=c+d-35\) for the total loss from the ten axis capacities \(q-4\). If \(c\ge d\), take \(u=q-\max_i a_i\) all-ones terms and make the coordinate sum \(q\) on a maximizing axis, zero elsewhere. If \(d>c\), take \(u=\lceil(q-a_5)/3\rceil\) copies of \(v\) and make the coordinate sum \(q\) on axis 5, zero elsewhere. In either case \(u\le\max(c,d)<q/9\). The nonpivot axes need at most \(2u\le q-4-E\) copies apiece, and the total absolute axis imbalance is \(q+3u\). Reaching length \(5q\) therefore needs \(2(q-u)\) opposite pairs; at least \(5(q-4)-E-(q+3u)\ge2(q-u)\) remain.

**Three block-height columns.** Across all six ordered block-size triples, the \(q/9\) grid certified 261,709,107 of 261,713,430 rounded boxes, allowing opposite-axis pairs to fill the length in steps of two. All 4,323 misses passed a direct single-column test. Specifically, let \(p=(q-1)/2\), let \(D\) be total column capacity, and put \(g_j=q-\max_{i\text{ in block }j}m_i\), \(g=\min(g_1,g_2)\). Every miss forced \(\min_i m_i>p\) and one of two conditions:

- If \(D\le2q-3\) and \(3g\le q\), a height-zero column needs \(g_1\) copies, and any nonzero height needs at most \(g\), to permit either imbalance parity. The total absolute imbalance is then at most \(3q-2\), within the length bound. After pooling repeated heights, avoiding all these witnesses would require \(D\le(g_1-1)+2(g-1)<35+2\sum_i(q-4-m_i)=D\).
- Otherwise the largest column capacity \(C\) satisfies \(C\ge g_1\). Taking \(u=\min(C,p)\) copies permits a parity change on the first block and keeps total absolute imbalance at most \(3q-2-u\), again within the length bound.

As an indexed-count check, at \(q=27\), with \(a=(23,23,23,23,23)\), \(b=(6,23,23,23,23)\), and \(c=d=26\), the exact count was \(N_{135}=18333591658564615224134256165855221477517215426396092884771874172605902\). One witness uses four all-ones terms, positive-axis counts \((23,19,19,8,0)\), and negative-axis counts \((0,23,23,12,4)\): its length is 135 and its integer sum is \((27,0,0,0,0)\).
