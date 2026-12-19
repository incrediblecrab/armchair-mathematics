REPORT:

**No counterexample exists in this four-port splice family.** The local screen and the final wiring check together exclude all 5,875,776 labeled choices. This leaves the general \(k\ge3\) question open and does not challenge the \(k=2\) theorem.

Of the 101 four-edge heavy matchings, 29 survived the local screen. The other 72 had a retained heavy arc with four internally vertex-disjoint bypasses inside its own copy: 36 matchings had one such arc, 32 had two, and four had three. No inter-copy wiring can destroy those bypasses.

For the 29 survivors, **all \(29^2(4!)^2=484{,}416\) ordered wirings were strongly 4-connected, but none was minimal**. Every wiring had 14 vertices of degree pair \((5,4)\) and 14 of pair \((4,5)\), in \((d^-,d^+)\) order. Exactly 112 of 126 arcs were critical: the 104 nonheavy arcs and all eight new crossing arcs. **Every one of the 14 retained heavy arcs was removable.** A separate reachability check covered all 3,683 vertex-deletion sets per wiring, both intact and after removing any one retained heavy arc: when one copy lost two or three vertices, the other remained strongly connected and could be contracted to one vertex.

For an explicit certificate showing why even the corresponding-port twist fails, remove \(y_0x_0,y_1x_2,y_2x_3,y_4x_5\) in each copy \(A,B\), sending each freed tail to the corresponding head in the other copy. After removing \(A:y_0\to A:x_1\), four bypasses remain. Their interior sequences are
\[
(A:y_1,A:x_0),\quad
(A:y_5,A:x_4),\quad
(A:y_6,A:y_2),\quad
(B:x_0,B:x_1,B:y_1,A:x_2,A:x_6).
\]
They are pairwise disjoint, so no deletion of three vertices avoiding the endpoints can witness criticality. The fourth bypass uses the splice itself—the obstruction the local screen alone cannot see.
