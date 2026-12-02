REPORT:

The rooted SAT search found a **27-vertex avoider**, so \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{12})\ge 28\). This rules out the downward-counterexample hypothesis at \((3,12)\). It matches the conjectured lower bound but does not establish equality.

**Explicit colouring:** Convert the hexadecimal integer below to binary, padding on the left to exactly 351 bits. Assign the bits from left to right to pairs \((i,j)\), \(1\le i<j\le27\), in lexicographic order; `1` is red and `0` is blue.

`000007e00016f002f63000ece157b0eabd815427ea84fd5ec1509eaf60a13d7b04273d804e1309890c080000`

**Exact certificate:** Independent enumeration found **0 red triangles in 2,925 triples** and **0 blue \(\mathrm{AP}_{12}\) copies in 17,383,860 twelve-subsets**. Each twelve-subset was tested in the paper’s traversal order \(1,12,2,11,3,10,4,9,5,8,6,7\), relative to its sorted vertices.

The colouring attains the 215-blue-edge bound, with 136 red edges. Vertex 6 has red neighbourhood \(\{7,8,10,12,14,16,17,18,19,21,22\}\), a nonconsecutive blue 11-clique. Every blue pair has a common red neighbour, so the witness also satisfies saturation.
