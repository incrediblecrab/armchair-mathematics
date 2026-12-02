REPORT:

**Neither block prescription gives a counterexample at \(k=3\).** Of 55,296 strongly 3-connected labelled assignments, 576 made all eight matching arcs critical. Every one of those 576 still had at least 13 removable skeleton arcs.

Each prescription had \(24^4=331{,}776\) labelled assignments. The computation tested all 137 sets \(S\) with \(|S|\le2\). The last two columns count assignments, not isomorphism classes.

| Prescription | Legal | Strongly 3-connected | Exactly 4, 5, 6, 7, 8 matching arcs critical | Among all-eight cases: exactly 40, 41, 42, 43 of 56 arcs critical |
|---|---:|---:|---|---|
| Cycle + reverse | 193,536 | 28,672 | 4,928; 11,264; 9,088; 3,072; 320 | 128; 96; 32; 64 |
| Cycle + alternate | 193,680 | 26,624 | 2,816; 10,240; 10,240; 3,072; 256 | 160; 32; 64; 0 |

**Family-wide certificate of nonminimality.** In any leaf, delete its ports \(a,b\). Strong connectivity requires both an exit from and an entrance to the two nonport vertices. Their only external incidences are their matching arcs, so label them \(p\to s\) and \(t\to q\). The skeleton arc \(p\to q\) then has three internally vertex-disjoint bypasses:
\[
p\to a\to q,\qquad p\to b\to q,\qquad p\to s\leadsto t\to q.
\]
The third uses the connected bidirected skeleton outside the leaf. Any deletion of at most two vertices preserving \(p,q\) leaves a bypass, so every path using \(p\to q\) can be rerouted. Deleting either endpoint already removes the arc. Thus \(p\to q\) is removable in **each** leaf of every strongly 3-connected assignment. This rules out the proposed family, not the general \((3,3)\)-vertex analogue.
