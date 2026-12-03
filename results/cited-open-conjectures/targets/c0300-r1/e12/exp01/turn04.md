REPORT:

No counterexample. **Every join of two different patches among \(C-0\), \(C-11\), and \(R-x\) has \(\chi_f(G)=5/2<8/3\), for every port bijection and every triple of positive path lengths.** This rules out the proposed family, not the general conjecture.

The exact computation covered all \(3\cdot6\cdot 2^3=144\) labeled joins with lengths in \(\{1,2\}\), including all 90 requested mixed-length cases. All were planar, triangle-free, and subcubic. The 90 cases gave \((n,\alpha)=(31,13)\) in 18 cases, \((29,12)\) in 36, \((30,12)\) in 12, and \((30,13)\) in 24.

**Rebuildable certificate.** Each integer below is a five-bit mask with exactly two bits set; adjacent vertices have disjoint masks. Vertex order is increasing, omitting the deleted vertex. For \(R\), number \((a,b,u,v,c,d)\) by \(0,\ldots,5\) on the first rail and \(6,\ldots,11\) on the second, with \(x=12,y=13\).

| Patch | Port order | Vertex masks |
|---|---|---|
| \(C-0\) | \(1,4,6\) | 3, 12, 17, 12, 3, 20, 10, 20, 9, 18, 6, 24, 5, 18, 9 |
| \(C-11\) | \(15,3,12\) | 9, 6, 17, 12, 18, 9, 18, 5, 24, 3, 12, 20, 10, 20, 3 |
| \(R-x\) | \(13,2,8\) | 18, 3, 12, 12, 5, 24, 9, 3, 20, 20, 18, 12, 3 |

All three ordered port-mask triples are \((3,12,20)\). For each of the six port bijections, enumerating the \(5!=120\) permutations of the right patch’s bit positions realized **every prescribed pattern of intersecting versus disjoint endpoint masks**, each at least four times. Choose disjoint masks on length-one seams and intersecting masks on length-two seams. In the latter case at least two bits are unused by either endpoint; assign those to the interior vertex. Longer paths require no further search: replacing any edge with masks \(A,B\) by the path \(A,B,A,B\) adds two edges and preserves disjointness.

Choosing one bit uniformly now gives an independent set containing each vertex with probability exactly \(2/5\). Conversely, every join retains a pentagon: use \(11,12,13,14,15\) in \(C-0\), or \(0,1,2,3,4\) in \(C-11\). Unit weights on that pentagon and zero elsewhere give \(W=5,A=2\), certifying the matching lower bound. Thus unequal patches and mixed seam lengths never raise this family above \(5/2\).
