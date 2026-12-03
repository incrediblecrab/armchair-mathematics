REPORT:

**No counterexample exists in the specified blow-up family at \(k=3\) or \(4\).** Every expansion with minimum indegree and outdegree at least \(k\) and no vertex of degree pair \((k,k)\) already contained a cycle in its heavy-arc bipartite graph. None passed the necessary forest test for minimality.

Of the \(7!=5{,}040\) second Hamilton cycles, 1,625 were arc-disjoint from the fixed cycle and 1,037 gave strongly 2-connected unions. These reduced to 69 nonisomorphic bases. Testing all 6,136 eligible nonuniform weight vectors per base gave 423,384 base–weight cases at each \(k\).

| \(k\) | Met degree bounds, no \((k,k)\) vertex | Also strongly \(k\)-connected | Also passed heavy-forest test | Minimum individually removable arcs among strong cases |
|---:|---:|---:|---:|---:|
| 3 | 132,447 | 127,780 | 0 | 14 |
| 4 | 16,128 | 15,480 | 0 | 21 |

**Rebuildable minimizers.** Both use the directed cycles \((0,1,2,3,4,5,6,7)\) and \((0,2,4,7,3,1,6,5)\), closed back to 0. Replace each vertex by an independent class and each base arc by all arcs from its tail class to its head class.

| \(k\) | Class sizes in order \(0,\ldots,7\) | Vertices / arcs | Intact deletion sets checked | Removable bundle sizes for \(5\to0,\ 7\to0,\ 7\to3\) |
|---:|---|---:|---:|---|
| 3 | \(2,2,1,2,1,1,2,3\) | 14 / 49 | 106 | \(2+6+6=14\) |
| 4 | \(3,2,2,2,2,2,2,3\) | 18 / 81 | 988 | \(6+9+6=21\) |

In both examples, classes 0–3 have \((d^-,d^+)=(k+1,k)\) and classes 4–7 have \((k,k+1)\). Direct checks on the expanded graphs found strong connectivity after **every** deletion of fewer than \(k\) vertices. Testing one arc from each of the 16 bundles found exactly the three removable bundles listed; permutations within classes carry the result to every arc in that bundle.

The hypothesis is exhausted for these bases and weights. The exclusion supports the joint-vertex conclusion within this family only; it does not settle the general \(k\ge3\) question.
