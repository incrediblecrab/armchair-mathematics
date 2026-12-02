REPORT:
**The cyclic-shift family has \(q=0\) for every \(k\ge2\).** The one-edge deficit is a property of the proposed template, not of the graphs. This rules out the hypothesis as a source of counterexamples and does not settle the general question.

An explicit colouring certificate uses three sheet words, each in vertex order \(0,\ldots,9\), with \(A,B,C,D\) of radii \(1,1,2,3\):
```
U = AABABBBACC
V = BABACACDBA
W = BBABACDBAD
```
Use the Petersen cycles \(012340\) and \(579685\) and spokes \(i(i+5)\) for \(0\le i<5\). Cut \(01\) and \(69\) in each sheet; join \(1_i\) to \(0_{i+1}\) and \(6_i\) to \(9_{i+1}\) cyclically. The exact joined-pair distance test accepts \(U\to W,\ U\to V,\ V\to W,\ W\to U\), including same-sheet shortcuts. No path of length at most three can cross two distinct boundaries: that would require traversing between a left and a right port inside a sheet, and these port sets are disjoint and nonadjacent. Thus **\(UW\) and \(UVW\) can be concatenated in any cyclic order**. For odd \(k\ge3\), use \(UVW(UW)^{(k-3)/2}\); for even \(k\), use \((UW)^{k/2}\). At \(k=7\), direct BFS on the assembled graph gave class sizes \((25,27,11,7)\) and minimum within-class distances \((2,2,3,4)\).

The full Boolean transfer matrix had 200 labelled states and 6,180 transitions. Its only cyclic strongly connected component had 192 states and period one; the other eight states were acyclic singletons. The numbers of nonzero diagonal entries of \(M^k\) were 0 at \(k=1\), 180 at \(k=2\), and 192 at every tested \(k=3,\ldots,12\) and at \(k=1{,}000{,}003\). The two explicit blocks, rather than extrapolation from those powers, certify all lengths \(k\ge2\).
