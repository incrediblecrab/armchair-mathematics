REPORT:

**\(D(22,4)\) has girth exactly \(26\), so this case is not a counterexample.** The search found 2,574 compatible path pairs through the zero edge. One pair gives the following explicit \(26\)-cycle, attaining the paper’s lower bound \(g_{22}=26\).

Use \(2=\omega\), \(3=\omega+1\), with \(\omega^2=\omega+1\). Starting at the indicated all-zero vertex, take the following vertex colors in order, including the starting color:

```text
L-zero, 13 steps:  0 1 1 0 0 1 1 3 3 0 0 1 1 3
R-zero, 12 steps:  0 3 3 1 1 0 0 3 3 1 0 3 3
```

Each next color uniquely determines the neighbor: solve (1) in increasing coordinate order, setting \(r_1=0\) on the right or \(l_1=l_2\) immediately after computing \(l_2\) on the left. Both paths end at the right vertex
\[
(3,0,3,2,0,3,1,1,3,2,1,3,0,3,3,0,3,1,1,3,0,2,2).
\]
Their predecessor colors are \(1\) and \(3\). Follow the first path, reverse the second, and close along the zero edge. Exact replay gave **26 distinct vertices** and verified all \(26\cdot21=546\) coordinate equalities in (1), including the closing edge.

The enumeration covered all \(3^{12}=531{,}441\) right-start paths and \(3^{13}=1{,}594{,}323\) left-start paths that avoid the zero edge initially and do not backtrack. Exactly 2,574 pairs had equal full endpoints; every one had different predecessor colors. Thus the failure of profiles with at most two exceptions did not indicate an absence of \(26\)-circuits.
