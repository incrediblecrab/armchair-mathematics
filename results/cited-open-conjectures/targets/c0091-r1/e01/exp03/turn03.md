REPORT:

**No counterexample occurs in the specified census.** All 263 eligible cubic plane graphs admit a proper 2-homogeneous colouring with at most four colours. Exactly 136 require four; the other 127 require three.

| Triangulation order | Dual order | Eligible graphs | Minimum 3 | Minimum 4 | Marked pentagons with 8/10 placements extending | With 10/10 |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 14 | 2 | 0 | 2 | 2 | 8 |
| 10 | 16 | 6 | 1 | 5 | 0 | 29 |
| 11 | 18 | 16 | 4 | 12 | 0 | 67 |
| 13 | 22 | 239 | 122 | 117 | 0 | 971 |

A placement specifies which two pentagon edges carry the singleton labels; the other three carry the repeated label. For every successful placement, the facial-parity solution was integrated to a vertex colouring and checked directly: every edge was proper and every open neighbourhood saw exactly two colours. An independent census using vertex-colour constraints gave the exact minima above.

**The only local obstruction occurred on two pentagons of the same graph.** To rebuild it, start with the octahedron on rim cycle \(0,1,2,3,0\) and poles \(4,5\). Subdivide edges \((0,1),(0,4),(0,3)\) in that order with vertices \(6,7,8\), each time joining the new vertex to both current common neighbours of the edge’s endpoints. Take the plane dual. On the pentagon corresponding to pole \(4\), index the boundary edges by its cyclic link \((1,2,3,7,6)\). Exactly the singleton pairs \(\{3,7\}\) and \(\{7,6\}\) fail to extend. Nevertheless, with dual vertices ordered by the lexicographically sorted triangulation triples (each triple sorted internally), a valid colouring is
\[
(0,1,1,2,0,3,3,2,2,0,1,2,0,0).
\]

Thus adjacent pentagons can rule out individual placements, but they never ruled out all ten on any tested face. This obstruction search is exhausted at the requested orders; it does not settle Question 4.1 in general.
