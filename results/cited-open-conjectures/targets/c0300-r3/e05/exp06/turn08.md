REPORT:

**No counterexample.** All 60 inequivalent four-\(Q\) port assignments are planar and triangle-free, and every one has \(\alpha(G)=20\) and \(\chi_f(G)=13/5<8/3\). In fact, all four blocks can use a five-set **with probability one** while every vertex has marginal \(5/13\). The forbidden all-three trace does not obstruct the coloring.

With trace bits ordered \((a_1,a_2,b_4)\), the exact unit-weight table is \(M(0)=4\) and \(M(1)=M(2)=M(4)=M(5)=M(6)=5\); traces 3 and 7 are impossible. Maximizing the sum over compatible trace tuples gave 20 in every assignment. Uniform vertex weights therefore give \(20/52=5/13\), and exact \((13:5)\)-colorings give the reverse inequality. Thus the requested normalized weighted optimum is **\(5/13\)** in all 60 cases.

One reproducible certificate assigns each block’s ports, in the stated order, to its three neighbors in increasing block order. Using bits \(a_i=i,\ b_i=7+i\), take the local five-set multiset
`1234,1234,2472,3109,4436,6409,6468,6472,8362,8362,9235,9253,12309`.
Choose uniformly from the following 13 global trace tuples, with one digit per block:
`1212,1461,1461,1614,1614,2121,2141,2421,4114,4142,4216,6126,6242`.
In each block choose uniformly among local entries with its specified trace. No connector has both ends selected. Each block sees traces \(1,2,4,6\) with multiplicities \(5,3,3,2\), matching the local multiset, in which every vertex occurs five times.

**Mixed blocks.** I tested the 25 symmetry-inequivalent cubic-vertex punctures of the tight 8- and 16-vertex cores, together with \(Q\) and the sharp gadget with ports \((4,6,6)\). Their local normalized optima were \(3/8\) for seven types, \(5/13\) for six, and \(2/5\) for fourteen. At demand \(3/8\), all 26 ordinary types admitted, up to port order, the same eight-color trace multiplicities \((0,2,2,1,3,0,0,0)\), indexed by trace \(0,\ldots,7\). Keeping the sharp gadget’s repeated bits equal gave 1,296 labeled template assignments: 24 created triangles, and **all 1,272 others** admitted exact eight-color couplings, covering 64 symmetry classes.

Every triangle-free mixture attained the minimum of its four local optima, with **one exception up to symmetry**. Take four sharp gadgets, join their vertices 4 along the block matching \(01,23\), and join their vertices 6 along the other four block pairs. This graph has \(\alpha=11\) and normalized optimum **\(11/28>3/8\)**. To see the upper bound, the selected vertices 6 can lie in only one matched pair; in the other pair at most one vertex 4 can be selected. Thus some block has empty trace and contributes at most two vertices, while the others contribute at most three each.

For the matching lower certificate, choose the following four-block independent-set masks with respective probabilities \(3/7,1/7,2/7,1/7\):
`(67,52,52,3)`, `(84,70,52,6)`, `(70,70,52,6)`, `(70,70,52,36)`.
Bit \(v\) denotes local vertex \(v\) in the sharp gadget from the log. Average over block permutations preserving the matching and, independently in each block, the reversal \((0\,1)(2\,3)\). Every vertex then has marginal \(11/28\).

The tetrahedral hypothesis is **ruled out for the tested family**. Gluing can lower the attainable marginal, but its only strict loss here was from \(2/5\) to \(11/28\), not below \(3/8\). This does not settle the general conjecture.
