REPORT:

**No counterexample. Every prefix transfer in this family strictly increases the distance spectral radius unless it merely permutes the root branches.** This rules out the proposed mechanism, not counterexamples of other shapes.

For the requested seed, both trees have \(n=15\), \(\Delta=3\), and full levels through depth two. Filling the depth-three slots consecutively within each branch, exact Sturm counts on the two distance characteristic polynomials give
\[
47.745524<\rho(4,1,0)<47.745525
<48<
48.280453<\rho(3,2,0)<48.280454.
\]
The endpoints are exact rationals. Across \((b,h)=(2,2),(2,3),(2,4),(3,2),(3,3),(4,2)\), the exact \(F\)-sign test certified **3,203 increases**, including 546 single-leaf and 250 aligned whole-star comparisons. The smallest certified gap lower bound came from \((16,16,16,16,14)\to(16,16,16,15,15)\), where
\[
\frac{5097}{62500}<\rho(T)-\rho(C)<\frac{40777}{500000}.
\]

**Why the sign persists for all parameters.** Put \(H=h+1\). In the full tree through depth \(H\), eliminate the vertices above the last level from \(tI-D\), with \(t>\rho(D_{\rm core})\). The resulting Schur complement on the leaf slots is
\[
S=K-\gamma\mathbf1\mathbf1^\top,\qquad
K=tI+\sum_{j=1}^H q_jJ_j,
\]
where \(J_j\) indicates that two slots share their first \(j\) edges, and every \(q_j>0\). Selecting a subset of slots just selects the corresponding principal submatrix: deleting leaves changes no surviving distance.

To verify the coefficients directly from distances, take the contrast \(+1,-1\) on descendants of two siblings at depth \(j\). On its depth profiles, indexed by \(0\le r,s\le H-j\), the matrix of \(tI-D\) is
\[
M_{rs}=t\delta_{rs}+2\sum_{i=0}^{\min(r,s)}b^{s-i}.
\]
Consecutive row differences and column differences with multiplier \(b\) make this tridiagonal, with first diagonal \(t+2\), subsequent diagonals \((1+b)t+2\), and off-diagonals \(-t,-bt\). Its final elimination pivot is \(t+z_{H-j}\), where
\[
z_{-1}=0,\qquad z_0=2,\qquad z_{r+1}=2+\frac{btz_r}{t+z_r}.
\]
These values strictly increase. Thus \(q_j=(z_{H-j}-z_{H-j-1})/b^{H-j}>0\) matches the pivot on every sibling contrast. Those contrasts span the orthogonal complement of \(\mathbf1\), leaving only the displayed \(\gamma\) term.

For selected slots \(A\), write \(c(A)=\mathbf1^\top K_A^{-1}\mathbf1\). Capacities add across root branches. Within a branch, adding \(q_jJ_j\) changes the sum \(s\) of its child capacities to \(g(s)=s/(1+q_js)\), by the rank-one inverse formula. The key is that \(g\) is **strictly increasing and strictly concave**.

Indeed, for a branch of capacity \(m\) slots, its prefix function \(f(k)\) satisfies
\[
f(a)+f(c)\ \ge\ f(\min(m,a+c))+f(\max(0,a+c-m)).
\]
To see this by induction, the one-slot case is immediate. At the next level, before applying \(g\), the prefix sum is \(s(k)=\lfloor k/m\rfloor f(m)+f(k\bmod m)\). The displayed inequality on the two remainders says that packing two prefixes into the most concentrated pair cannot increase their total \(s\). Packing also decreases the smaller \(s\), strictly if the pair changes up to permutation, since \(s(k)\) is strictly increasing. Applying increasing, strictly concave \(g\) therefore strictly decreases the sum for every changed pair. This proves the induction. In the complete tree the two affected branches are already the most concentrated pair, so every nontrivial transfer gives \(c(T)>c(C)\).

Finally take \(t=\rho(C)\). The core has strictly smaller radius, so elimination is valid. The selected \(S_C\) is positive semidefinite and singular, forcing \(\gamma c(C)=1\). Since \(\gamma c(T)>1\), the vector \(K_T^{-1}\mathbf1\) gives a negative quadratic form for \(S_T\). Hence \(tI-D(T)\) is not positive semidefinite: **\(\rho(T)>\rho(C)\)**, exactly the opposite of a counterexample.
