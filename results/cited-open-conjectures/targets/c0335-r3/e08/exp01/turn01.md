REPORT:

**The graft-and-sort hypothesis proves the conjectured minimum.** For every feasible \((n,\Delta)\), the complete tree \(C\) minimizes the distance spectral radius even among trees of maximum degree **at most** \(\Delta\). The graft inequality is strict even when the two parent coordinates tie. The final sorting inequality need not be strict, but that is enough to prove the minimum.

**1. The variational comparison has the required direction.** Write \(\tau_v=2-\deg(v)\). Two identities follow directly from tree distances:
\[
LD=\tau\mathbf1^\top-2I,\qquad D\tau=(n-1)\mathbf1.
\]
For the first, exactly one neighbor of \(v\) is closer to a target other than \(v\). For the second, either component of a cut edge on \(m\) vertices has original degree sum \(2m-1\), hence \(\tau\)-sum \(1\). Each edge therefore contributes \(1\) to each entry of \(D\tau\).

Normalize the positive Perron vector \(x\) by \(\mathbf1^\top x=\rho(T)\). The identities give
\[
(L+2I/\rho(T))x=\tau,\qquad \tau^\top x=n-1.
\]
Thus \(F_T(t)=\max_y Q_T(y)=\tau^\top(L+tI)^{-1}\tau\) equals \(n-1\) at \(t=2/\rho(T)\), with optimizer \(x\). Since \(F'_T(t)=-\|(L+tI)^{-1}\tau\|^2<0\), for every tree \(S\) of order \(n\),
\[
F_S(t)\ge n-1\quad\Longleftrightarrow\quad \rho(S)\le 2/t.
\]
Choose a minimizer \(T\) under the degree cap and fix \(t=2/\rho(T)\). No admissible tree can then have \(F_S(t)>n-1\).

**2. A vacancy cannot precede an occupied parent.** Root \(T\) at a minimum coordinate of \(x\). For an edge from parent \(v\) to child \(w\), distance-row subtraction gives
\[
\rho(T)(x_w-x_v)=\mathbf1^\top x-2\sum_{i\text{ in the subtree at }w}x_i.
\]
Every root branch consequently has at most half the mass, and every proper subtree of such a branch has strictly less. Coordinates are nondecreasing along root paths. Order vertices by increasing coordinate, putting ancestors first in ties; this works also when a centroid edge splits the mass exactly in half.

Let \(H(u)\) be the optimized contribution of attaching a particular subtree to a parent of coordinate \(u\), relative to leaving the subtree off. If its child contributions have coefficients \((a_i,b_i,c_i)\) in the form below, completing the square at its root gives
\[
\begin{aligned}
A&=1+t+\sum_i(1-a_i),& B&=1+\sum_i(b_i-1),\\
H(u)&=-2u-u^2+\sum_i c_i+\frac{(B+u)^2}{A}
     =c+2(b-1)u-(1-a)u^2,
\end{aligned}
\]
where \(a=1/A,\ b=B/A,\ c=\sum_i c_i+B^2/A\). The term \(-2u\) accounts for the receiving parent’s degree increase. Starting with empty sums at a leaf, induction gives \(A>1,\ B\le1\), hence \(a<1,\ b<1\). In particular, **\(H'(u)<0\) for every \(u\ge0\).**

Suppose an earlier vertex \(p\) has a vacant slot and a later vertex \(q\) has a child. Move that child’s subtree from \(q\) to \(p\). This respects the cap and creates no cycle, because \(p\) is outside the moved subtree. After optimizing the subtree, the change at the old outside coordinates is \(H(x_p)-H(x_q)\). It is positive if \(x_p<x_q\). If \(x_p=x_q\), the value is unchanged, but the partial derivative at \(p\) changes from zero to \(H'(x_p)<0\). Decreasing that coordinate slightly therefore gives a strict improvement. Both cases contradict extremality.

As an exact check of the tied case, under cap \(3\) this move across the middle edge of \(P_4\) gives \(K_{1,3}\). Direct elimination gives
\[
F_{K_{1,3}}(t)-F_{P_4}(t)
=\frac{2(1+t)}{(4+t)(2+t)}>0.
\]

**3. Sorting the slots produces the complete tree.** The vacancy result forces child counts to fill capacities in vertex order: \(\Delta\) at the root and \(\Delta-1\) thereafter, with at most one partially filled parent before the zero counts. Number the ordered vertices \(v_0,\ldots,v_{n-1}\). List occupied parent slots in that order and assign slot \(j\) to child \(v_j\), for \(1\le j<n\). Its parent has index less than \(j\): the original children \(v_1,\ldots,v_j\) already used \(j\) distinct slots at vertices of index less than \(j\). Thus the assignment is a tree, and filling those slots consecutively in breadth-first order is exactly the construction of \(C\).

Every vertex retains its degree. At the same vector \(x\), the only term of \(Q\) that can change is \(-\sum_{\rm edges}(x_{\rm parent}-x_{\rm child})^2\). Matching the two coordinate lists in sorted order minimizes that sum by rearrangement. Consequently
\[
F_C(t)\ge Q_C(x)\ge Q_T(x)=n-1,
\qquad\text{so}\qquad \rho(C)\le\rho(T).
\]
For feasible fixed maximum degree, \(n\ge\Delta+1\), so \(C\) attains degree \(\Delta\) itself. The trivial one- and two-vertex cases are immediate. Hence there is no counterexample to the stated minimum.
