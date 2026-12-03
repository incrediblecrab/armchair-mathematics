REPORT:

**No counterexample or cost-one near miss was found at \(k=4,n=22\).** The best pair was **(6,6)**: six \((4,4)\) vertices originally, and six after an optimal valid rematching. The bidirected \(K_{4,18}\) control gave \((18,18)\). Across 6,144 initial reductions the minimum cost was 11; structured starts reached 8, mutations reached 7, and the SAT search reached 6. Rematching sometimes helped—one matrix went from 16 to 13—but did not improve the best result.

**Exact local exclusion.** Starting from the 100-arc cost-six graph in turn 4, allowing arbitrary deletions of old arcs and retaining exactly one or two new arcs yielded 603 and 150,886 distinct minimal digraphs, respectively. None had cost below 6. All 366,145 choices of three new arcs were screened for cost at most 1; none admitted such a completion. Thus any counterexample or cost-one near miss in this template must use **at least four arcs absent from that particular graph**. A further 26,819 guided exchanges also failed to beat 6, but were not exhaustive.

A reproducible best example has the following original out-neighbor masks (bit \(j\) denotes head \(j\), labels start at zero) and optimal row-to-column matching \(p\):
```text
out = [23280,3153936,17136,17200,1512,3400,7552,8199,24072,45058,106498,237568,491520,983040,1671168,2490372,917506,3932160,1572869,3145733,2097159,15]
p   = [0,4,2,5,10,6,7,13,8,9,16,11,12,19,14,15,17,20,18,21,1,3]
```
Its matrix \(B=I+A\) has seven rows and eleven columns of degree above five. The hub diagonals \(0,2\) are both forced and each pairs a high row with a high column. A matching using \(t\) high-high entries therefore has exactly \(22-7-11+t=4+t\) low-low entries. Since \(t\ge2\) and the displayed matching attains six low-low entries, **six is optimal for this matrix**.

In the contraction, \(i\to j\) iff \(i\ne j\) and \(B_{i,p[j]}=1\). It passed all **1,794** vertex-deletion tests, and each of its **101** arcs had a checked separator of at most three vertices blocking tail-to-head reachability after that arc was deleted. Its \((4,4)\) vertices are exactly **\(1,9,11,12,14,21\)**. The search thus looks unpromising near the tested graphs; the evidence is consistent with the \(k=4\) analogue, not a proof of it.
