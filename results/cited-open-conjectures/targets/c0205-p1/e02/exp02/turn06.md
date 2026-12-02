REPORT:

**No counterexample. The rooted-splice hypothesis fails for every gadget order \(n\le 9\):** there is no minimally strongly 3-connected digraph of those orders with exactly one \((3,3)\) vertex. The obstruction comes before splicing: no gadget exists even when heavy-arc separators are allowed to contain the root.

The exact SAT search allowed every high semidegree from \(4\) to \(n-1\). Let \(r,c\) count vertices of high outdegree and high indegree, respectively. Up to arc reversal, the results were:

| Order | \((r,c)\) profiles tested | Result |
|---|---|---|
| 7 | \((3,3)\) | 4 UNSAT |
| 8 | \((3,4),(4,4)\) | 8 UNSAT |
| 9 | \((3,5),(4,4),(4,5),(5,5)\) | 16 UNSAT |

Each profile covered all four intersection sizes of the root’s two neighborhood triples. The profiles are exhaustive: Mader’s separate four-vertex lower bounds give \(r,c\le n-4\), while a unique \((3,3)\) root requires \(r+c\ge n-1\). These inequalities also exclude \(n<7\).

The search required an arc across every ordered cut after two vertex deletions and, for each heavy arc, a cut after at most two deletions on which it was the **only** crossing arc. Light arcs are critical by degree. All 28 cases finished without using the heavy-arc forest or fragment-disjointness constraints. Later independent checks timed out and add no evidence.

This rules out the proposed construction at the tested sizes, not the higher-\(k\) analogue. A viable one-root gadget would need at least 10 vertices, giving a two-copy splice on at least 18.
