REPORT:

No counterexample was found at \(n=9\). The search exhausted all three-point extensions of **27,709** nine-sum-free 14-point seeds, distinct up to translation. Of these, 88 came from random greedy growth from the empty set and 27,621 from deletion and regrowth.

The exact restricted-sumset tests retained 69,236 single-point extensions and 24,031 compatible pairs across the seeds. They produced **442 triangles on 442 seeds**, including 351 seeds with trivial affine stabilizer. Every triangle \((x,y,z)\) failed the final test: \(-(x+y+z)\in\Sigma_6(B)\), so six distinct seed points and all three new points formed a nine-point zero sum.

One triangle missed by exactly one witness. Take \(B=\{1,3,4,5,6,7\}\times\{0\}\;\cup\;(C_9\setminus\{5\})\times\{1\}\) and add \((0,0),(2,0),(8,0)\). Direct enumeration of all 24,310 nine-subsets found exactly one zero sum: the completed row \(C_9\times\{0\}\).

The asymmetric-seed hypothesis looks unpromising in this sample: pairwise compatibility did occur, but never survived the six-point test. This does not exclude untested seeds or establish \(g(C_9^2)=17\).
