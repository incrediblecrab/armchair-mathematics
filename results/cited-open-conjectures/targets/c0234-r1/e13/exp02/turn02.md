REPORT:
**\(g(D(54,4))=58\).** An explicit 58-cycle attains the paper’s lower bound, so the proposed Jordan-block obstruction fails. This pair is not a counterexample.

Encode \(\mathbb F_4\) by \(2=\omega,\ 3=\omega+1\), where \(\omega^2=\omega+1\). The SAT model gave the 29-entry word
```text
d = (1,2,3,1,2,2,1,1,2,3,1,2,3,2,2,3,1,1,1,3,1,1,1,1,1,1,1,1,1)
```
Starting at the all-zero edge, use **\(d\) twice** as coordinate-0 increments, alternating endpoints continuously: the first copy starts on the left and the second on the right. After each increment, hold the opposite endpoint fixed and solve (1) in increasing coordinate order, copying \(l_2\) to \(l_1\) immediately on a left update and keeping \(r_1=0\). Both endpoints returned to zero. The replay gave **58 distinct side-labeled vertices, zero cyclic backtracks, and all \(58\cdot53=3074\) incidence residuals zero**.

The algebraic check agreed: for \(D=\operatorname{diag}(d)\) and \(H\) the ordinary 29-cycle adjacency matrix, the model satisfied all 28 equations \(Hy_{j+1}=Dy_j\) with \(y_0=\mathbf1\). Thus \(D^{-1}H\) has a single nilpotent Jordan block of size 29. Independently, for \(e_i=(d_i d_{i+1})^{-1}\) with cyclic indices, all 14 nonleading matching coefficients vanished, giving \(P_e(x)=x^{29}\).
