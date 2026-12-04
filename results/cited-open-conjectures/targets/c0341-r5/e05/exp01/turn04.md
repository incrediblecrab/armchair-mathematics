REPORT:

**No counterexample: all 3,168,576 admissible simple expansions in the eight-face search admit a \((7:3)\)-coloring.** This rules out the proposed obstruction for the enumerated family, not for planar graphs in general.

The enumeration found **291** bridgeless cubic plane maps on 12 vertices, including parallel edges. It started with three parallel edges and repeatedly joined two subdivision points on one face, allowing both points on the same edge. This covers the maps: in an ear decomposition of a 2-connected cubic map, the last ear must be a single edge, since otherwise its internal vertices would have degree two. Deleting that edge and suppressing its endpoints reverses the construction.

Enforcing dual degree nine and internal weight at most nine on every triple gave **10,952,794** length assignments before symmetry reduction and **4,019,413** map-symmetry representatives. Of these, **3,168,576** were simple after zero-length contraction and path expansion; **4,504** had all lengths positive. These counts are of assignments, not necessarily distinct expanded graphs.

The coloring check was integral. For endpoint triples of overlap \(c\), a path of length \(2s\) extends exactly when \(3-c\le s\), and one of length \(2s+1\) extends exactly when \(c\le s\). Every retained assignment had branch triples satisfying these tests simultaneously, so all path interiors extend independently. **At least 380,440 representatives failed the restricted \(C_7\) test but passed the full triple test**; none required a fractional relaxation. For any nonnegative vertex weights, the seven resulting independent color classes count every vertex exactly three times, giving \(3W\le 7A\) throughout the search.
