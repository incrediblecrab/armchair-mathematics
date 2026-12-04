> For real \(n\times m\) matrices \(M\) consider the inequality
> \[
> \left\|\sum_{xy} M_{xy}u_xv_y^{T}\right\|_{F}\leq\beta_C
> \qquad\text{for all unit vectors }u_x,v_y. \tag{20}
> \]

- “Consider a correlation Bell functional for binary sharp observables, \(\beta=\sum_{x=1}^{n}\sum_{y=1}^{m}M_{xy}\langle A_x\otimes B_y\rangle\), where \(M\) is a real matrix of coefficients for the \(n\) settings of Alice and the \(m\) settings of Bob.”
- “For every unit vector \(u_x\in\mathbb R^r\)” … “with unit vectors \(v_y\) for Bob”
- “where \(\|\cdot\|_F\) is the Hilbert–Schmidt (Frobenius) norm.”
- “The classical bound is \(\beta_C=\max_{s,t}s^TMt\) over sign vectors \(s\in\{\pm1\}^n\) and \(t\in\{\pm1\}^m\), which are the deterministic local assignments.”


Added by a person on December 4, 2026, after reading the statement on the rendered page (arXiv:2611.24604v1, PDF p. 11, Proposition 2 and the paragraph below it). The paper does not assert Eq. (20); it asks the reader to “consider the inequality”, states in part (i) what “its validity for all M” is equivalent to, proves it when min(n, m) ≤ 3 (part (iii)), and says below the proposition: “For n, m ≥ 4 the correlation polytope has other facets, and Eq. (20) is open.” The statement tested here is that validity: for all integers n, m ≥ 1, every real n×m matrix M, and all real unit vectors u_1, …, u_n ∈ ℝ^r and v_1, …, v_m ∈ ℝ^s (any r and s; padding with zeros makes r = s), the Frobenius norm of the r×s matrix Σ_{x,y} M_{xy} u_x v_y^T is at most β_C = max_{s ∈ {±1}^n, t ∈ {±1}^m} s^T M t. A counterexample is one explicit matrix M with n, m ≥ 4 and explicit unit vectors for which ‖Σ_{x,y} M_{xy} u_x v_y^T‖_F > β_C, with both sides computed exactly.
