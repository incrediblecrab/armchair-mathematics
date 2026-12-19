REPORT:
**The hypothesis \(R_{\mathrm{ord}}(\mathrm{MC}_9,\mathrm{AP}_4)\le 25\) is false.** The unrestricted CNF (2,290 variables, 28,522 clauses) was SAT. Its colouring of \(K_{25}^{<}\) avoids both patterns, proving \(R_{\mathrm{ord}}(\mathrm{MC}_9,\mathrm{AP}_4)\ge 26\). This matches the conjectured lower bound; it neither proves equality nor refutes Conjecture 4.13.

To rebuild the colouring, index the pairs \((i,j)\), \(1\le i<j\le25\), lexicographically starting at 0. Edge \(t\) is red iff bit \(t\) of this mask is 1, counting from the least significant bit; otherwise it is blue:

`0x3b3dc7df8feffdfc3ff7ff5fff7ff0fffdfffc7fffbffffbfffd3ffffbffffc1fffffbffff8`

**Exact certificate:** Direct enumeration found **0 red cycles among 2,042,975 increasing 9-tuples**, testing all eight successive edges and the closing edge. It found **0 blue paths among 12,650 increasing 4-tuples** \(a<b<c<d\), testing the three edges of the traversal \(a,d,b,c\).
