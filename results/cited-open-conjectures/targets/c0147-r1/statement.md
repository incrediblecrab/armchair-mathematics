> With regard to Schur positivity, Haglund conjectured (see [1, Eq. (1)]) that, for every partition \(\mu\) and every positive integer \(k\), the symmetric function
> \[
> \frac{J_\mu(x;q,q^k)}{(1-q)^{|\mu|}}
> \]
> has Schur coefficients in \(\mathbb Z_{\ge 0}[q]\).

- “A composition of \(n\) is a sequence \(\alpha=(\alpha_1,\alpha_2,\ldots,\alpha_l)\) of positive integers satisfying \(\sum_i\alpha_i=n\), denoted by \(\alpha\models n\). Each \(\alpha_i\) is called a part of \(\alpha\), and the number of parts is called the length of \(\alpha\), denoted by \(\ell(\alpha)\). The sum of the parts of \(\alpha\), denoted by \(|\alpha|\), is called the size of \(\alpha\). A partition is a composition such that the parts are weakly decreasing. If \(\sum_i\lambda_i=n\), we say that \(\lambda\) is a partition of \(n\) and write \(\lambda\vdash n\).”

- “In the same work, Macdonald also defined the integral form Macdonald polynomials \(J_\mu(x;q,t)\) with coefficients in \(\mathbb Z[q,t]\):
  \[
  J_\mu(x;q,t)=P_\mu(x;q,t)\prod_{c\in\mu}(1-q^{\operatorname{arm}(c)}t^{\operatorname{leg}(c)+1}).\tag{1.1}
  \]”

- “Given a partition \(\lambda=(\lambda_1,\ldots,\lambda_k)\), its diagram is an array of unit squares, called cells, with \(\lambda_i\) cells in the \(i\)th row from the bottom, left-justified. We often identify \(\lambda\) with its diagram. A cell in row \(i\) and column \(j\) is denoted by \((i,j)\).”

- “Given a cell \(c\in\lambda\), the arm (resp. coarm) length of \(c=(i,j)\) is the number of cells in row \(i\) to the right (resp. left) of \(c\) in \(\lambda\), denoted by \(\operatorname{arm}(c)\) (resp. \(\operatorname{arm}'(c)\)). The leg (resp. coleg) length of \(c=(i,j)\) is the number of cells in column \(j\) strictly above (resp. below) \(c\) in \(\lambda\), denoted by \(\operatorname{leg}(c)\) (resp. \(\operatorname{leg}'(c)\)).”

- “Let \(\Lambda_{\mathbb F}\) denote the \(\mathbb F\)-algebra of symmetric functions in infinitely many variables \(x=(x_1,x_2,\ldots)\) with coefficients in \(\mathbb F=\mathbb Q(q,t)\). For a partition \(\lambda=(\lambda_1,\ldots,\lambda_l)\), the monomial symmetric function \(m_\lambda\) is defined by \(m_\lambda=\sum x^\alpha\), where the sum is over all sequences \(\alpha=(\alpha_1,\alpha_2,\ldots)\) obtained by rearranging \((\lambda_1,\ldots,\lambda_l,0,0,\ldots)\), and \(x^\alpha=x_1^{\alpha_1}x_2^{\alpha_2}\cdots\).”

- “For partitions \(\lambda,\mu\vdash n\), we define the dominance order by \(\mu\le\lambda\) if
  \[
  \mu_1+\cdots+\mu_i\le\lambda_1+\cdots+\lambda_i\qquad\text{for all }i\ge 1,
  \]
  where both partitions are extended by zeros.”

- “The power sum symmetric function \(p_\lambda\) is defined by \(p_\lambda=\prod_i p_{\lambda_i}\), where \(p_n=\sum_i x_i^n\).”

- “The Macdonald polynomials \(P_\mu=P_\mu(x;q,t)\) are the unique symmetric functions satisfying
  \[
  P_\mu=m_\mu+\sum_{\lambda<\mu}u_{\mu\lambda}(q,t)m_\lambda,\qquad
  \langle P_\lambda,P_\mu\rangle_{q,t}=0\text{ if }\lambda\ne\mu,
  \]
  for suitable coefficients \(u_{\mu\lambda}(q,t)\in\mathbb F\); see [14, 15]. Here, \(\langle\cdot,\cdot\rangle_{q,t}\) is the inner product on \(\Lambda_{\mathbb F}\) determined by
  \[
  \langle p_\lambda,p_\mu\rangle_{q,t}
  =\delta_{\lambda\mu}z_\lambda\prod_{i=1}^{\ell(\lambda)}
  \frac{1-q^{\lambda_i}}{1-t^{\lambda_i}},\qquad
  z_\lambda=\prod_{r\ge1}r^{m_r(\lambda)}m_r(\lambda)!,\tag{2.1}
  \]
  where \(m_r(\lambda)\) is the multiplicity of \(r\) in \(\lambda\).”

- “For a partition \(\lambda\), a semistandard Young tableau of shape \(\lambda\) is a filling of \(\lambda\) with positive integers such that the entries are weakly increasing from left to right in each row and strictly increasing from bottom to top in each column. We use \(\operatorname{SSYT}(\lambda)\) to denote the set of semistandard Young tableaux of shape \(\lambda\).”

- “The Schur function \(s_\lambda\) is defined combinatorially by
  \[
  s_\lambda=\sum_{T\in\operatorname{SSYT}(\lambda)}x^T,
  \]
  where \(x^T=\prod_i x_i^{a_i}\) with \(a_i\) the number of occurrences of \(i\) in \(T\).”

- “We note that each of \(\{m_\lambda\}\), \(\{e_\lambda\}\), \(\{h_\lambda\}\), \(\{p_\lambda\}\), and \(\{s_\lambda\}\) forms a basis of the space of symmetric functions. With a slight abuse of notation, for any of the bases \(\{g_\lambda\}\) listed above, we write \([g_\lambda]f\) for the coefficient of \(g_\lambda\) in the expansion of a symmetric function \(f\in\Lambda_{\mathbb F}\) in that basis.”
