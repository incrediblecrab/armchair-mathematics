> The universal bound for \(N'\) modes is a statement about \(Q\). With \(G=\operatorname{diag}(g_i)\), \(g_i=\nu_i^2/\Gamma(\nu_i)\), the inequality \(F\leq(4-2\sqrt{2})\,\mathcal F_{\mathrm{local}}^{\max}\) for every response vector \(\lambda\) is
> \[
> Q\preceq 2(4-2\sqrt{2})\,G. \tag{S33}
> \]

- “Take two uncorrelated modes with covariances \(\nu_1 I_2\) and \(\nu_2 I_2\), each width at least the vacuum value 1, and one parameter \(\Theta\) that enters the state only through those widths. Write \(\mu_i=\Theta\,\partial_\Theta\nu_i\) for the response of each width, so that \(\Theta=T\) with Eq. (S2) returns the thermal pair of the Letter.”
- “\(\displaystyle \Theta^2\mathcal F_i^{\mathrm{loc}}=\frac{\mu_i^2}{\Gamma(\nu_i)},\qquad \Gamma(\nu)=\min\{2\nu^2,(\nu+1)^2\}\)” “Summing Eq. (S7) over the two modes gives the benchmark \(\mathcal F_{\mathrm{local}}^{\max}=\mathcal F_1^{\mathrm{loc}}+\mathcal F_2^{\mathrm{loc}}\) that a joint measurement has to beat.” “The input is a product state, so the joint outcome density factorizes for every choice of settings, and the chain rule turns the total Fisher information into one term per mode.”
- “Take \(N\) modes with widths \(\nu_i\) and responses \(\mu_i\), a passive \(N\)-port network \(U\) followed by one homodyne per output, and record the real quadrature of each output.” “Take mode 3 to be a vacuum ancilla, \(\nu_3=1\) and \(\mu_3=0\).”
- “Let \(N'\) count the modes together with any vacuum ancillas, let \(L\subset\mathbb R^{2N'}\) be the Lagrangian subspace of the \(N'\) commuting quadratures that the homodynes record, and let \(A\) hold an orthonormal basis of \(L\) in its rows, so that the records are \(y=Ax\) with covariance \(C=AVA^T\) and response \(\partial C=ADA^T\), \(D=\bigoplus_i\mu_i I_2\).”
- “With \(B=C^{-1/2}AV^{1/2}\), which obeys \(BB^T=I\), the Fisher information \(\tfrac12\operatorname{Tr}[(C^{-1}\partial C)^2]\) becomes \(\tfrac12\operatorname{Tr}[(B\Lambda B^T)^2]\) with \(\Lambda=V^{-1/2}DV^{-1/2}=\bigoplus_i\lambda_i I_2\) and \(\lambda_i=\mu_i/\nu_i\). Since \(\Pi=B^TB\) is the orthogonal projector onto \(\tilde L=V^{1/2}L\),
  \[
  F=\tfrac12\operatorname{Tr}\!\left[(\Pi\Lambda\Pi)^2\right],\qquad
  \Pi\tilde\Omega\Pi=0,\qquad
  \tilde\Omega=\bigoplus_i\nu_i^{-1}J, \tag{S28}
  \]
  where the second relation is the Lagrangian condition \(u^T\Omega v=0\) on \(L\) rewritten for \(\tilde L\), because \(V^{-1/2}\Omega V^{-1/2}=\tilde\Omega\).”
- “Write \(Q_i=\Pi E_i\Pi\) for the compression to \(\tilde L\) of the projector \(E_i\) on the plane of mode \(i\). Each \(Q_i\) is positive with rank at most two, its eigenvalues \(\alpha_i\geq\beta_i\) lie in \([0,1]\), \(w_i=\alpha_i+\beta_i\) is the occupation of the plane, and \(\sum_i Q_i=I\) on \(\tilde L\). With the Gram matrix \(Q_{ij}=\operatorname{Tr}(Q_iQ_j)\geq0\),
  \[
  F=\tfrac12\sum_{ij}\lambda_i\lambda_jQ_{ij}
   =\tfrac12\sum_i w_i\lambda_i^2
    -\tfrac12\sum_{i<j}Q_{ij}(\lambda_i-\lambda_j)^2, \tag{S29}
  \]
  the second form following from \(\sum_j Q_{ij}=w_i\).”
- “Proposition 3 settles \(N'=3\), ancillas included. For \(N'\geq4\), Proposition 1 rests on one algebraic lemma, Eq. (S33) under \(\sum_i Q_i=I\) and Eqs. (S31)–(S32).”
