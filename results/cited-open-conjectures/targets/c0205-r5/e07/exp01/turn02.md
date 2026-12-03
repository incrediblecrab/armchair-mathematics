REPORT:

**No counterexample occurs in this family.** For every \(k\ge3,\ m\ge4\), the proposed digraph has no \((k,k)\) vertex, but exactly \(2k+1\) arcs are dispensable. Removing them together gives the **unique** minimally strongly \(k\)-connected spanning subdigraph, which has exactly \(4k+2\) vertices of degree pair \((k,k)\).

**Exact computation.** At \(k=3,m=4\), the graph has 24 vertices, 84 arcs, \(q=11\), and a spanning heavy path of 23 arcs. Number vertices from 0 in bag order \(X_1,Y_1,\ldots,X_4,Y_4\), with labels \(0,1,2\) within each bag. Exactly seven arcs are dispensable:
\[
3\to1,\quad 4\to2,\quad 5\to0,\quad 15\to18,\quad
21\to12,\quad 22\to19,\quad 23\to20.
\]
All 301 vertex-deletion sets of size at most two preserved strong connectivity, both before and after removing all seven arcs together. Testing every single-arc deletion against those same 301 sets gave a disconnecting witness for each of the other 77 arcs.

Exact vertex-split flows also tested \(k=3\) at \(m=5,8,12\); \(k=4\) at \(m=4,7\); and \((k,m)=(5,4),(6,5),(8,4)\). In every instance, the minimum endpoint-excluding separator size in \(D-uv\) was \(k\) for the predicted \(2k+1\) arcs and \(k-1\) for every other arc.

**Why the defect cannot vanish.** Let \(B\) consist of all \(k\) left-cap arcs, the \(k-1\) remaining right-cap arcs, and the two label-0 neighbor arcs across the last boundary. In \(D-B\), after at most \(k-1\) vertex deletions, each clique remains nonempty and each full matching retains an arc. If all three partial matchings retain an arc, the surviving bag connections are strongly connected. If one vanishes, its \(k-1\) disjoint nonzero-label arcs consume the entire deletion budget, so every label-0 vertex survives. The first \(m-2\) columns remain strongly connected, and the label-0 route
\[
Y_{m-2}\to X_{m-1}\to X_m\to Y_m\to Y_{m-1}\to X_{m-2}
\]
joins all four remaining bags to that prefix. Thus \(B\) is simultaneously removable.

Every nonheavy arc is critical by degree. For every heavy arc outside \(B\), cut between its two columns and delete the other \(k-1\) crossing heads in the forward direction, or crossing tails in reverse. This leaves the chosen arc as the sole crossing in its direction; at the last boundary the deletion also blocks the extra label-0 crossing. Hence every arc outside \(B\) is mandatory. The arcs of \(B\) have disjoint endpoints, so deleting \(t\) of them creates exactly \(2t\) vertices of degree pair \((k,k)\).

The dispensable fraction is exactly \(2/n\), but minimality requires **zero** dispensable arcs, not a vanishing fraction. This rules out the proposed family, not the general \(k\ge3\) analogue.
