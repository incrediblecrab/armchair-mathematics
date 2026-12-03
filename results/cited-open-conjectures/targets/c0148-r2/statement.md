> Furthermore, Wilson [20] conjectured that, for every negative integer \(k\), the expression obtained by replacing \((1-q)\) with \((q-1)\) and multiplying by a suitable power of \(q\) is also Schur positive.

- “With regard to Schur positivity, Haglund conjectured (see [1, Eq. (1)]) that, for every partition \(\mu\) and every positive integer \(k\), the symmetric function
  \[
  \frac{J_\mu(x;q,q^k)}{(1-q)^{|\mu|}}
  \]
  has Schur coefficients in \(\mathbb Z_{\ge 0}[q]\).”
- “A composition of \(n\) is a sequence \(\alpha=(\alpha_1,\alpha_2,\ldots,\alpha_l)\) of positive integers satisfying \(\sum_i\alpha_i=n\), denoted by \(\alpha\vDash n\).” “The sum of the parts of \(\alpha\), denoted by \(|\alpha|\), is called the size of \(\alpha\). A partition is a composition such that the parts are weakly decreasing.”
- “In the same work, Macdonald also defined the integral form Macdonald polynomials \(J_\mu(x;q,t)\) with coefficients in \(\mathbb Z[q,t]\):
  \[
  J_\mu(x;q,t)=P_\mu(x;q,t)\prod_{c\in\mu}(1-q^{\operatorname{arm}(c)}t^{\operatorname{leg}(c)+1}).\tag{1.1}
  \]”
- “Given a partition \(\lambda=(\lambda_1,\ldots,\lambda_k)\), its diagram is an array of unit squares, called cells, with \(\lambda_i\) cells in the \(i\)th row from the bottom, left-justified. We often identify \(\lambda\) with its diagram. A cell in row \(i\) and column \(j\) is denoted by \((i,j)\).”
- “Given a cell \(c\in\lambda\), the arm (resp. coarm) length of \(c=(i,j)\) is the number of cells in row \(i\) to the right (resp. left) of \(c\) in \(\lambda\), denoted by \(\operatorname{arm}(c)\) (resp. \(\operatorname{arm}'(c)\)). The leg (resp. coleg) length of \(c=(i,j)\) is the number of cells in column \(j\) strictly above (resp. below) \(c\) in \(\lambda\), denoted by \(\operatorname{leg}(c)\) (resp. \(\operatorname{leg}'(c)\)).”
- “For a partition \(\lambda\), a semistandard Young tableau of shape \(\lambda\) is a filling of \(\lambda\) with positive integers such that the entries are weakly increasing from left to right in each row and strictly increasing from bottom to top in each column. We use \(\mathrm{SSYT}(\lambda)\) to denote the set of semistandard Young tableaux of shape \(\lambda\).”
- “The Schur function \(s_\lambda\) is defined combinatorially by
  \[
  s_\lambda=\sum_{T\in\mathrm{SSYT}(\lambda)}x^T,
  \]
  where \(x^T=\prod_i x_i^{a_i}\) with \(a_i\) the number of occurrences of \(i\) in \(T\).”
- “Haiman [11] proved that \(\widetilde H_\mu(x;q,t)\) is Schur positive, i.e., its Schur coefficients belong to \(\mathbb Z_{\ge 0}[q,t]\).”
