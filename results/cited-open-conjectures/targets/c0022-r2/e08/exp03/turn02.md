REPORT:
**No counterexample: none of the 653 Heisenberg graphs is distance-regular.** Every graph was connected with diameter \(6\). Exact breadth-first search from the identity in each part counted, for every vertex in layer \(i\), its neighbors in layer \(i-1\). Left translation covers every choice of root.

For each \(p\in\{5,7,11,13,17\}\), all \(p^2\) parameter pairs had \(c_2=1\). The first failure split exactly as follows:

| Parameters | Number of graphs | First nonconstant inward count |
|---|---:|---|
| \(b\ne0\) | 600 | \(c_3\) |
| \(b=0,\ 3a\notin\{1,2\}\pmod p\) | 43 | \(c_3\) |
| \(b=0,\ 3a\in\{1,2\}\pmod p\) | 10 | \(c_4\) |

For explicit witnesses, take the identity in part \(0\) as root. At \((p,a,b)=(5,0,1)\), the layer-three vertices \((0,1,3)\) and \((2,1,1)\) in part \(1\) have **1 and 3** neighbors in layer two. At \((5,2,0)\), the layer-four vertices \((1,0,0)\) and \((0,1,1)\) in part \(0\) have **3 and 5** neighbors in layer three.

The proposed sweep is exhausted. No graph qualifies for the paper’s score comparison, so this family neither refutes nor establishes the endpoint conjecture.
