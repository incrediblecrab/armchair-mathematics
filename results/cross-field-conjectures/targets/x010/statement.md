> **Conjecture Σ (Finite-Dictionary Conjecture).** For every convex polygon \(P\) with \(0\in\operatorname{int}P\) and every \(\rho>1\), \(s_W(P,\rho)=L_S(P,\rho)\).

- “Let \(P\subset\mathbb{R}^2\) be a compact convex body with \(0\in\operatorname{int}P\), \(\rho>1\) and \(\Lambda=\operatorname{diag}(1,\rho)\); write \(x=(u,v)\).”

- “**Definition 2.1.** A design consists of distinct sites \(x_1,\ldots,x_N\in P\), masses \(p_i>0\) with \(\sum_i p_i=1\), and conductances \(J_{ij}=J_{ji}\geq 0\) satisfying
  \[
  \sum_{j\ne i}J_{ij}(x_i-x_j)=p_i\Lambda x_i,\qquad i=1,\ldots,N. \tag{2.1}
  \]
  The number of states is the number of distinct sites with positive mass. The graph is allowed to be reducible. Its moments are \(A=\sum_i p_i u_i^2\) and \(B=\sum_i p_i v_i^2\). The capacity is \(s_W(P,\rho)=\sup\min(A,B)\) over all designs, and \(s_N\) denotes the supremum over designs with at most \(N\) sites.”

- “The number of states always means the number of distinct sites with positive stationary mass; massless relay vertices can be eliminated and are not counted. If the prescribed rates are \(\lambda_1>0\) and \(\lambda_2>\lambda_1\), replacing \(Q\) by \(Q/\lambda_1\) normalizes the problem to \(\rho=\lambda_2/\lambda_1\).”

- “Let \(P\) be a convex \(n\)-gon with \(0\in\operatorname{int}P\).”

- “**Definition 8.1 (Dictionary).** \(S(P,\rho)\) consists of: the vertices; the intersections of the sides with the coordinate axes; for each side \(E\) with outer normal \(n_E\), the points of \(E\) with \(n_E\cdot\Lambda x=0\); and for each vertex \(h\) and side \(E\), the roots on \(E\) of the leaf equation (A.2) (if \(K_h\equiv 0\) on \(E\), only its endpoints). \(|S|=O(n^2)\). Let \(L_S(P,\rho)\) be the value of \(\max\min(A,B)\) over designs on \(S\) — a finite linear program.”

- “A leaf \(x\) attached to \(h\) satisfies \(J_{xh}(x-h)=p_x\Lambda x\); hence \(h=x-s\Lambda x\) with \(s>0\) and
  \[
  K_h(x):=\det(x-h,\Lambda x)=\rho(u-h_u)v-u(v-h_v)=0. \tag{A.2}
  \]”
