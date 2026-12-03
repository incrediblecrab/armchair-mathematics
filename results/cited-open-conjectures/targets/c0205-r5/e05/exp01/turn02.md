REPORT:
**No counterexample exists in this branched-tree family.** All 180 forward placements admit a strongly 3-connected completion with the required degrees. **0 of 180** admit three simultaneous private witnesses at \(x_0\), and **0 of 180** admit all ten. Testing all 28,050 ordered cuts with \(|S|=2\) by SAT gave a sharper result: 120 placements admit no private heavy arc at all; the other 60 admit at most one, attainable at \(x_0\).

The exact maximum is therefore **30 critical arcs out of 39**: 29 by degree and one by private cut. An attaining digraph has outgoing row masks `(28, 88, 146, 7, 552, 1283, 1410, 325, 708, 1065, 568)` in vertex order \(x_0,\ldots,x_4,y_0,\ldots,y_5\), with bit \(j\) denoting an arc to vertex \(j\). It passes all 67 vertex-deletion tests. Its sole critical heavy arc is \(y_4\to x_0\): after deleting \(S=\{x_3,y_0\}\), it is the only arc from \(P=\{x_4,y_4,y_5\}\) to \(V\setminus(P\cup S)\).

This excludes the proposed template, not the general \(k\ge3\) analogue.
