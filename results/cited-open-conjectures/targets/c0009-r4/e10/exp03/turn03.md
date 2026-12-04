REPORT:

**All 20 proposed interleavings are excluded already on 39 vertices.** No coloring of their 380 cross edges avoids both forbidden graphs. Inserting the 40th vertex in any of the 40 gaps preserves the obstruction, so all 800 placements are certified exclusions, with no timeouts. This construction gives no counterexample to Conjecture 4.7; it does not settle the conjecture at \((10,5)\).

For \(h=0,\ldots,19\), the maximum conflict-matching sizes were respectively:
`60, 59, 59, 59, 60, 61, 60, 59, 60, 61, 61, 61, 60, 61, 62, 63, 62, 62, 61, 60`.
None reached 98. What ruled the layouts out was **forced-color propagation**: eight contradiction traces of 3–13 steps covered all 20 layouts. Each inference was replayed against the actual vertex order, checking a red alternating path in either orientation or a blue sorted five-perimeter.

For example, the same three-step certificate works for \(h=3,4\). In each path below, every edge except the indicated cross edge is fixed red:

1. \(A_7,A_0,A_6,A_1,A_5,A_2,A_4,B_2,B_4,B_3\) forces \(A_4B_2\) blue.
2. \(A_{16},A_1,A_{14},A_2,A_{12},A_4,B_8,B_5,B_7,B_6\) forces \(A_4B_8\) blue.
3. The sorted five-tuple \(B_2,A_4,B_8,B_{11},B_{15}\) now has blue perimeter: its first two edges were just forced, and the other three, including \(B_{15}B_2\), are fixed blue in \(B\).
