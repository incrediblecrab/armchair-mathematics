REPORT:

**No counterexample exists in the tested cube family.** All **65,947,891,514,976** labeled capacity vectors \(c\in\{0,\ldots,8\}^{16}\) of total 68 on \(\{0,1\}^4\subset C_9^4\) have \(N_{36}>0\). This is the deciding length at the conjectured threshold: \(D(C_9^4)=33\), \(k_0=\lceil 33/9\rceil=4\), and \(36+33-1=68\).

For each pair of opposite faces, I matched selections of complementary lengths \(9j\) and \(36-9j\) whose three remaining coordinate residues were opposites in \(\{0,\pm3e_1,\pm3e_2,\pm3e_3\}\). One axis left 6,109,602,624 labeled capacities unresolved; all four axes left just **3,952**, in **19 cube-symmetry orbits**. A single projected witness, \(x=(0,6,7,5,7,5,4,2)\), excluded all 19: each orbit has an orientation where \(x\) fits the paired capacities and its attainable fourth-coordinate interval contains a multiple of 9.

An independent indexed-coefficient computation on the 19 residual orbits gave \(N_{36}\) ranging from **107,227,955,386,731** to **654,439,318,952,888**. The residual minimum occurs at the capacity vector below, in binary vertex order \(0,\ldots,15\). The second row is one witness; it selects 36 terms with integer coordinate sums \((18,18,18,27)\).
```text
capacity: 0 1 7 0 8 0 2 8  8 0 8 8 1 8 8 1
witness:  0 1 0 0 4 0 0 4  6 0 4 7 1 6 3 0
```

This rules out interior capacities as well as extreme ones in this family. It does not settle the conjecture for arbitrary sequences over \(C_9^4\) or for larger multipliers.
