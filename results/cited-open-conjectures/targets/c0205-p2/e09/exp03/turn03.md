REPORT:

**No counterexample exists in the proposed family.** At \(k=3\), the specified degrees and the prohibition on \(X\to Y\) already rule out minimal strong 3-connectivity. The obstruction does not depend on the planted cycles, the shore restrictions, or the choice of bridge endpoints. It does not exclude other order-21 degree profiles or settle the general analogue.

**Exact obstruction.** In \(B=I+A\), there are 12 high rows and 12 high columns, each with five entries. There are 21 heavy arcs. If the digraph were minimally strongly 3-connected, each heavy arc \(uv\) would have a witness rectangle \(L\times R\) containing only \(uv\), with \(|L|+|R|=19\). This uses 17 zero incidences: \(|R|-1\) at row \(u\) and \(|L|-1\) at column \(v\). By Lemma 2.1 these uses are disjoint at each endpoint. The 21 witnesses therefore use 357 of the \(24(21-5)=384\) available incidences. Two high copies incident with no heavy arc would waste 32, more than the slack of 27.

Consequently, no two high rows can be identical. If identical rows had no high neighbor, both would be unused. If they shared a high column \(c\), at least one of their entries at \(c\) would be a heavy arc. In its witness, remove column \(c\) and add the other identical row. This gives a **zero** rectangle of size-sum 19, with a nonempty column side since \(c\) has degree five. Its two omitted labels disconnect the digraph. The same argument excludes identical high columns.

Now an all-high side of a witness must have size \(t\ge4\). For a row side, the tail row has at most \(t+3\) available columns, and the other \(t-1\) rows must have distinct five-element neighborhoods within just \(t+2\) columns. This is impossible for \(t=1,2,3\); the column argument is identical.

Let \(q=|L\cap X|+|R\cap Y|\), the number of zero incidences spent on low copies in one witness. If \(L\cap X\ne\varnothing\), expansion and the prohibition on \(X\to Y\) give
\[
|L\cap X|+3\le 12-|R\cap(X\cup Z)|.
\]
Dually, if \(R\cap Y\ne\varnothing\), then \(|R\cap Y|+3\le12-|L\cap(Y\cup Z)|\). Both cannot be nonempty: adding the inequalities would give \(19\le18\). If exactly one is nonempty, the opposite side is all-high and has size at least four, so \(q\le12-3-4=5\).

The exact profile enumeration gave possible low spends \(0,\ldots,5\); 46 of the 336 labelled pinned partitions passed these individual filters. **None can participate in a full set of witnesses:** the 21 witnesses require at least \(21(17-5)=252\) high-to-high zero incidences. The high block has only \(12^2-21-3=120\) zero cells after accounting for the heavy arcs and three hub diagonals. Even counting each zero once at its row and once at its column gives only **240**, a deficit of 12.

**Direct computational control.** The planted bridge itself is feasible. With labels \(X=0,\ldots,8\), \(Y=9,\ldots,17\), \(Z=18,19,20\), the following out-neighbor masks pass **all 232** vertex-deletion tests:
```text
26,1048588,524298,1048594,1048616,321,262528,524608,193,1049620,
43136,94208,44032,22016,33376,212996,393249,786945,655744,329760,4118
```
Bit \(j\) denotes head \(j\). Exactly **one of its 21 heavy arcs** is critical: for \(15\to2\), deleting vertices \(\{0,9\}\) and that arc leaves reachable mask `1048032` from 15, which excludes 2. Each of the 54 nonheavy arcs has the degree witness obtained by deleting the low tail’s other two out-neighbors or the low head’s other two in-neighbors. The other 20 heavy arcs are individually dispensable. Thus the bridge is not the obstacle; simultaneous criticality is.
