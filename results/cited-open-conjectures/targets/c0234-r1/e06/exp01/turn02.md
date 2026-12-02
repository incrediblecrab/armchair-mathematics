REPORT:
**The hypothesis is false: \(D(18,5)\) has girth exactly 22.** Exhaustive enumeration of 1,048,576 normalized left arms and 262,144 normalized right arms found 275 pairs with identical terminal right vertices. All 275 had different predecessor left colors.

One 22-cycle has these successive **vertex colors** \((l_0,r_0)\), not increments:
```text
(0,0) (1,3) (3,2) (2,0) (0,1) (1,0) (0,1) (3,3) (2,2) (0,0) (1,1)
```
To rebuild it, start at the all-zero left vertex, read the colors alternately from left to right, then append left color 0. For each new vertex, solve (1) modulo 5 in order \(i=2,\ldots,18\), setting \(r_1=0\) on right vertices and \(l_1=l_2\) as soon as \(l_2\) is computed on left vertices.

Replay returned to the all-zero left vertex. All **374 incidence residuals were zero**, the 22 vertices before closure were distinct, and the 22 cyclic two-step color differences were
```text
1 3 2 4 4 3 3 1 1 4 4 1 3 2 4 4 3 3 1 1 4 4
```
Thus every cyclic backtrack test passed. The cycle attains the paper’s lower bound \(g_{18}=22\), so this parameter is not a counterexample to Conjecture 1.
