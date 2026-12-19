REPORT:

**No counterexample was found.** All three strip constructions avoid \((3,3)\) vertices, but none is minimally strongly 3-connected. The obstruction is arc minimality, not intact connectivity. This rules out the specified strip families, not the general \(k=3\) analogue.

For a heavy arc \(xy\), I counted its type as critical only if some \(S\), with \(|S|\le2\) and \(x,y\notin S\), leaves no \(x\)-to-\(y\) path in \((D-xy)-S\). I tested intact strong 3-connectivity separately.

| Strip | Maximum critical heavy types among intact graphs | Exact result |
|---|---:|---|
| Six-row triangle lift | \(1/5\) at \(L=2\); \(2/5\) at every \(L\ge3\) | Among 104,976 nearest-column parameter settings per \(L\ge3\), exactly 144 attain \(2/5\) at \(L=3\), and 252 at each \(L\ge4\). The full transfer vectors agree at lengths 5 and 6, certifying stabilization. |
| Paired hexagons | \(0/9\) at \(L=1\); \(3/9\) at every \(L\ge2\) | All 243 planted settings are intact and certify exactly the three \(ab\) types. No shifted setting certifies two heavy triples simultaneously. The clean-run terminal relations and parity repeat at lengths 6 and 8. |
| Two-spine matchings | \(0/9\) | Direct checks at \(L=1,2,3,33\) found three internally vertex-disjoint bypasses for each marked heavy representative in the checked graphs. The obstruction extends to every matching and length, as below. |

**Reproducible six-row near miss.** Take \(L=3\), number vertices \(6i+j\), and put bidirected triangles on rows \(0,1,2\) and \(3,4,5\) in each column. Add the following triples \((u,v,d)\), meaning \((i,u)\to(i+d\bmod3,v)\):
\[
(0,3,0),(1,3,1),(1,4,1),(2,4,1),(2,5,0),
(0,0,1),(3,5,1),(4,1,2),(5,2,2).
\]
All 172 intact deletion tests pass. The heavy arcs \(0\to3\) and \(2\to5\) have separators \(\{5,6\}\) and \(\{0,9\}\), respectively, after arc deletion. But deleting \(1\to9\) leaves the three bypasses
\[
1\to10\to9,\qquad 1\to0\to6\to9,\qquad
1\to2\to5\to3\to11\to9.
\]
Their interiors are disjoint, so no two deleted vertices can block all three. This explicitly certifies why the graph fails minimality.

For the **two-spine** family, if at most one vertex is deleted per spine, both bidirected cycles stay connected and a forward matching arc survives even after the marked arc is removed. If both deletions hit one spine, the marked endpoint on that spine either retains another crossing arc or has three distinct spine neighbors in the required direction, each with a crossing arc. At least one neighbor survives. Thus changing the matching offsets cannot make a heavy arc critical.
