REPORT:
The downward hypothesis is false. An avoiding colouring on 27 vertices gives \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{12})\ge 28\). Together with the logged upper bound, this gives **equality at 28**, not a counterexample to Conjecture 4.13.

On vertices \(1<\cdots<27\), index pairs \((i,j)\), \(i<j\), lexicographically starting at bit 0. Colour an edge red exactly when its bit is 1 in this mask, read least-significant bit first:
```
0x80848680b2d21a4a5b52d94b6296c696c0b49fd2d825a4fb5a4f02d27d3f48007b40007964003f48000
```

The mask has **137 red edges**. Exhaustive enumeration found **0 red triangles among 2,925 triples** and **0 blue alternating paths among 17,383,860 increasing 12-tuples**, using traversal ranks \(1,12,2,11,3,10,4,9,5,8,6,7\).

The witness came from centre gap 1: exactly one vertex of the centre’s 11-vertex red neighbourhood precedes it. Gap 0 timed out; the gap-1 witness alone rules out universal forcing on 27 vertices.
