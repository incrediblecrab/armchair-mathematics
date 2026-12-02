REPORT:

**\(g(D(22,8))=26\).** The proposed shear obstruction fails: of 229,376 degree-six moduli tested, 50,714 admitted solutions, yielding 186,466 solution classes and **47,814 complete peelings**. Peelings occurred for every nonzero leading coefficient.

An explicit 26-cycle uses this half-word twice, without reversal:
```text
7 7 7 1 7 7 7 6 1 7 7 7 1
```
Encode \(\mathbb F_8=\mathbb F_2[t]/(t^3+t+1)\) by coefficient bits, so \(7=1+t+t^2\) and \(6=t+t^2\). The modulus and solution producing this half-word have low-to-high coefficient lists \(a=(1,3,0,0,0,0,1)\) and \(y=(0,2,1,3,0,4)\).

Starting at the all-zero edge, add each digit to coordinate 0 of the moving endpoint, alternating left and right continuously across both copies. Hold the other endpoint fixed and solve (1) in increasing index order, setting \(l_1=l_2\) immediately after computing \(l_2\) and keeping \(r_1=0\). Both endpoints returned to zero. The cyclic vertex list had **26 distinct side-labeled vertices**, and all \(26\cdot21=546\) incidence residuals vanished. This certifies the upper bound of 26; the paper’s lower bound gives equality, not a counterexample.
