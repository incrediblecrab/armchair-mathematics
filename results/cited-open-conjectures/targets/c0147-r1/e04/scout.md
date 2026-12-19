I don’t know an earlier counterexample. Three classical constructions give exact checks on the proposed searches, including a closed-form boundary coefficient for the first and an independent way to compute the entire \(t=0\) layer for the second.

1. **Three-row boundary: skew-Schur branching and principal specialization.** Macdonald’s *Symmetric Functions and Hall Polynomials* (2nd ed., Chapters I and VI) gives both the Schur branching rule and the Macdonald Cauchy identity needed here. There is an explicit control **before** multiplying by the cell product:
   \[
   [P_B(Y;q,q^3)]\,s_\lambda[Y+qY+q^2Y]
   =q^{3a+15}(1+q)^6(1+q^2)^3.
   \]
   Indeed, order the nine letters in three blocks, one per \(y_i\). To attain \(B_1\), the first block must fill the first three rows: column strictness prevents it from reaching any higher row. Attaining \(B_1+B_2\) likewise forces the second block to fill the next three rows. The three independent shapes are \((m+2,m+1,m)\) for \(m=a+1,3,0\), each with specialization \(s_{(m+2,m+1,m)}(1,q,q^2)=q^{3m+1}(1+q)^2(1+q^2)\). Triangularity identifies this top monomial coefficient with the \(P_B\)-coefficient. For the interior targets, an independent way to perform the interval inversion is Macdonald’s first difference operator: its three-variable eigenvalues \(\sum_{i=1}^3 q^{\nu_i+3(3-i)}\) are distinct, since the exponents are strictly decreasing.

2. **Two-layer test: Hall–Littlewood duality and charge.** Writing \(n=|\mu|\), the first summand in the proposed test is known exactly:
   \[
   A(q)=\frac{K_{\lambda',\mu'}(q)}{(1-q)^n}.
   \]
   At \(t=0\), (1.1) gives \(J_\mu=P_\mu\), and Macdonald duality gives \(P_\mu(X;q,0)=\omega Q'_{\mu'}(X;q)\), where \(Q'\) is the transformed Hall–Littlewood function. Thus the classical Lascoux–Schützenberger charge formula computes \(A_d\) without the proposed Gram inversion. For \(B\), the Frobenius character formula and Murnaghan–Nakayama rule give an exact Schur Gram calculation: the linear correction to each \(t=0\) power-sum weight is that weight times \(m_1(\rho)\). Comparing the charge result with the Gram result for \(A_d\) checks the conjugations and normalization before interpreting any negative \(B_{d-k}\).

3. **Long one-cell move: the bialternant, Macdonald’s \(P\)-branching rule, and Pieri.** In the bialternant extraction, a prefix deficit of one forces the first \(j\) permutation indices, as a set, to be \(\{1,\ldots,j-1,j+1\}\). Two consecutive prefixes cannot both have this form, since prefix sets are nested. This justifies enumerating path matchings and then using the horizontal-strip branching coefficients for \(P\), not \(Q\). There is also a sign check shared with the two-layer test: for \(\lambda<\mu\), the total-degree-one part of the normalized Schur coefficient is \((q-t)N_{\lambda\mu}\), where \(N_{\lambda\mu}\) counts common one-box predecessors. Indeed, the linear perturbation of (2.1) inserts \((t-q)m_1(\rho)\); orthogonalization reverses the sign, and Pieri identifies the Hall matrix entry of \(p_1\partial/\partial p_1\) with \(N_{\lambda\mu}\). For the proposed move the unique predecessor is \(\mu-e_1=\lambda-e_r\), giving exactly \(+1\) at degree one for every tested \(k\). In the second search the same identity gives \(B(0)=-N_{\lambda\mu}\).

These are controls, not negative certificates: none determines the sign of an interior coefficient after all contributions are combined.
