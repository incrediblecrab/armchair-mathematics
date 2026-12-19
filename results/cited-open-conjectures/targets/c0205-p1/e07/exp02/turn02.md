REPORT:

**The icosahedral hypothesis is ruled out.** Every strongly 3-connected orientation in the proposed family has at least **two removable chords** and at least **eight removable arcs in total**. Both bounds are attained, but not together: among orientations with only two removable chords, at least ten cycle arcs are also removable.

The 1,280 undirected Hamiltonian cycles form 17 symmetry classes. Testing all \(2^{18}\) chord orientations for one cycle per class gave 4,456,448 assignments. Of these, 161,746 had degree pair \((3,4)\) or \((4,3)\) at every vertex, and 132,306 were strongly 3-connected. For each nonadjacent deletion pair, I tested for a chord in each direction between the two surviving cycle paths and recorded each sole crossing as a witness for that chord. I tested cycle arcs separately by reachability between the surviving path blocks. In 73,862 of the 132,306 strong orientations, **no heavy chord was critical**; none made every heavy chord critical.

**An eight-removal minimizer** is reproducible on vertices \(0,\ldots,11\). Bidirect the cycle in numerical order, closing at \(0\). In vertex order, the outgoing chord-neighbor sets are
\[
\{8\},\{5\},\{0\},\{0\},\{2,6\},\{2,10\},
\{9,10\},\{3,4\},\{3,11\},\{7,11\},\{1\},\{1\}.
\]
It passed all 79 vertex-deletion checks and has six vertices of each degree pair. Direct reachability after individual arc deletion found exactly six removable chords, \(4\to2,\ 5\to2,\ 6\to10,\ 7\to3,\ 8\to11,\ 9\to11\), and two removable cycle arcs, \(4\to3,\ 9\to10\).

For an explicit certificate of nonminimality, after deleting \(4\to2\) there are still three internally vertex-disjoint replacements: \(4\to3\to2\), \(4\to5\to2\), and \(4\to6\to10\to1\to2\). In contrast, the heavy chord \(5\to10\) is critical: after deleting vertices \(\{0,6\}\), it is the sole arc leaving \(\{1,2,3,4,5\}\). Thus the proposed separator mechanism does certify individual heavy chords, but never all of them in one orientation. This excludes the family, not the general \(k=3\) counterexample.
