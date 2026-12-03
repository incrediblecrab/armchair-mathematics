REPORT:
**The specified \((3,16)\) cyclic-interval family contains no counterexample.** Every contraction that is strongly 3-connected and avoids a \((3,3)\)-vertex has at least **17 dispensable arcs out of 57**. Five matrix rotation classes attain that minimum.

Up to column rotation and row relabeling, 116,170 matrices had the prescribed degrees. Testing every row subset \(T\) with \(1\le |T|\le13\) left 31,700 satisfying expansion; 6,343 of those admitted a perfect matching with no degree-4 to degree-4 pair. The literal subset test and an independent interval enumeration agreed: every expanding matrix had **18–36 unmarked entries**, all high-to-high. An allowed matching can absorb only one: the eight degree-4 columns already require eight of the nine degree-5 rows.

This obstruction tests minimality exactly. If a nonmatching entry \(rc\) is critical after contraction, some deletion of two vertices leaves \(rc\) as the sole arc from a nonempty shore \(T\) to its opposite shore. The matrix neighborhood of \(T\) then contains at most its \(|T|\) matched columns, the two separator columns, and \(c\). Expansion forces equality, and only \(r\) meets \(c\) in \(T\). Thus \(rc\) must be marked; every unmarked entry left off the diagonal is dispensable.

One optimum near miss is reconstructible from these zero-based arrays. Row \(r\) covers `length[r]` consecutive columns from `start[r]` modulo 16. Contract column `M[r]` with row \(r\) and omit the matched entries.

```text
start  = [0,0,1,2,4,5,6,6,7,8,10,11,12,13,14,15]
length = [4,5,5,5,4,4,4,5,5,5, 5, 5, 5, 4, 4, 4]
M      = [0,4,5,3,6,7,8,9,10,11,14,13,12,15,1,2]
```

Direct reachability replay over all **137** vertex-deletion sets of size at most two confirmed strong 3-connectivity and found exactly **40 critical and 17 dispensable arcs**. For example, after deleting \(7\to5\), the three detours \(7\to4\to5\), \(7\to6\to5\), and \(7\to8\to5\) survive any two internal-vertex deletions between them. The family is therefore ruled out; the general \(k\ge3\) question remains unresolved.
