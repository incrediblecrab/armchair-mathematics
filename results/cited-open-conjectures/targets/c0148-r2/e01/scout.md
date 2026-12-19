**The proposed three-row search cannot produce a counterexample.** Macdonald’s one-row generating function and Pieri rule give a Schur-positive formula in three variables for both proposed families, for **every** \(h\ge1\). This is a deduction from the classical identities, not a result I know to have been stated separately. I have no counterexample for the other two searches.

**1. Two-row inputs: use Pieri before enumerating fillings.** Set \(X=(x_1,x_2,x_3)\), \(b=2h-1\), and \([d]_q=(1-q^d)/(1-q)\). Define \(E_m\) by
\[
\sum_m E_m z^m=\prod_{i=1}^3\prod_{j=1}^h(1+q^{-j}x_i z).
\]
Each \(E_m\) is Laurent-Schur-positive: expanding one \(j\)-factor at a time gives products of elementary symmetric functions. The exact specialization is
\[
\frac{J_{(a,b)}(X;q,q^{-h})}{(q-1)^{a+b}}
=
\prod_{c\in(a,b)}[\operatorname{arm}(c)+1-h\operatorname{leg}(c)]_q
\begin{cases}
E_aE_b+q^{-h}[h]_q[h+2]_q E_{a+1}E_{b-1},&a=3h-1,\\
E_aE_b,&a=3h.
\end{cases}
\]
Every bracket in the product has positive argument: a cell of leg one has arm at least \(a-b\ge h\).

To verify the formula, take \(g_m=Q_{(m)}\) in Macdonald’s notation (*Symmetric Functions and Hall Polynomials*, 2nd ed., Ch. VI). Its generating function gives \(g_m=(-1)^mE_m\) at \(t=q^{-h}\), so \(g_m=0\) for \(m>3h\). For \(A\ge B\), the generic Pieri expansion of \(g_Ag_B\) has leading term \(Q_{(A,B)}\); the coefficient of \(Q_{(A+j,B-j)}\), \(1\le j\le B\), is
\[
\frac{(t;q)_j(q^{A-B+j+1};q)_j}
     {(q;q)_j(q^{A-B+j}t;q)_j}.
\]
There is no specialization pole when \(A-B\ge h\). Solving triangularly, by induction on \(B\), therefore gives \(Q_{(A,B)}=0\) in three variables when \(A>3h\) and \(A-B\ge h\). At \(A=3h\) no correction survives; at \(A=3h-1,\ B=2h-1\) only \(j=1\) survives, with Pieri coefficient \(-q^{-h}[h]_q[h+2]_q\). Multiplying by the standard factor \(J_\mu/Q_\mu=\prod_c(1-q^{\operatorname{arm}(c)+1}t^{\operatorname{leg}(c)})\) gives the displayed formula. Three-variable specialization preserves every Schur coefficient indexed by at most three rows, so this rules out exactly the proposed targets, not targets with four or more rows.

**2. Near-column targets: hook characters give an independent exact check.** The short horizontal-strip calculation can use Macdonald’s branching and evaluation identities at generic \(t\), as proposed. To check the cancellation by a different route, write \(J_\mu=\sum_{\rho\vdash n}c_\rho p_\rho\). Then the desired coefficient is \(\sum_\rho c_\rho\chi^{(r,1^{n-r})}(\rho)\). For \(r=2,3,4\), writing \(m_i=m_i(\rho)\), the character is exactly
\[
(-1)^{n-\ell(\rho)}[y^{r-1}]
(1+y)^{m_1-1}(1-y^2)^{m_2}(1+y^3)^{m_3}.
\]
This follows from the classical exterior-power construction of hook representations and conjugation by the sign character. Cycles longer than three affect only the overall sign here. It tests hook **targets** without assuming anything about hook inputs.

**3. Large \(\lvert k\rvert\): use character extraction before root isolation.** For either size-eight input, write \(\widetilde H_\mu=\sum_{\rho\vdash8}a_\rho(q,u)p_\rho\), using the Haglund–Haiman–Loehr filling formula. The Frobenius character formula then gives the entire numerator for each target:
\[
G_\lambda(q,u)=
\sum_{\rho\vdash8}a_\rho(q,u)\,\chi^\lambda(\rho)
\prod_{m\in\rho}(u^m-1).
\]
There are only 22 cycle types, and the classical Murnaghan–Nakayama rule supplies the characters. This gives exact input to the proposed polynomial-in-\(h\) test. A negative interval yields a certificate only after choosing an **integer** \(h\) in it and evaluating the coefficient exactly; a clean scan excludes only the tested degree ranges.
