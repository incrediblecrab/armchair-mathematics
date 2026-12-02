> **Conjecture 4.** Fix \(0 \leqslant \sigma < \tau \leqslant \infty\). If \(\lambda \succcurlyeq \mu\), then the Jack difference with parameter \(\tau\) is positive in the Jack semiring \(\mathrm{JS}^{\sigma}(\mathbb{R}_{\geqslant 0})\):
> \[
> \frac{P_\lambda(x;\tau)}{P_\lambda(\mathbf{1};\tau)}
> -
> \frac{P_\mu(x;\tau)}{P_\mu(\mathbf{1};\tau)}
> \in \mathrm{JS}^{\sigma}(\mathbb{R}_{\geqslant 0}).
> \tag{4.5}
> \]

- **Jack semiring (§4.2):** “\(\mathrm{JS}^{\sigma}(\mathbb{R}_{\geqslant 0})\) consists of \(\mathbb{R}_{\geqslant 0}\)-linear combinations of products of functions in \(\displaystyle \left\{\frac{P_\lambda(x;\sigma)}{P_\lambda(\mathbf{1};\sigma)}-\frac{P_\mu(x;\sigma)}{P_\mu(\mathbf{1};\sigma)}\ \middle|\ \lambda\succcurlyeq\mu\right\}\cup\left\{\frac{P_\lambda(x;\sigma)}{P_\lambda(\mathbf{1};\sigma)}\ \middle|\ \lambda\right\}\).”
- **Partitions and size (§1.2):** “A partition (of length at most \(n\)) is an \(n\)-tuple \(\lambda=(\lambda_1,\ldots,\lambda_n)\) of integers such that \(\lambda_1\geqslant\cdots\geqslant\lambda_n\geqslant 0\). Denote the set of such partitions by \(\mathcal{P}_n\). Let \(|\lambda|:=\lambda_1+\cdots+\lambda_n\) be the size of \(\lambda\).”
- **Majorization (§1.2):** “\(\lambda\) weakly majorizes \(\mu\), denoted by \(\lambda\succcurlyeq_w\mu\), if \(\displaystyle\sum_{i=1}^{k}\lambda_i\geqslant\sum_{i=1}^{k}\mu_i\), for \(k=1,\ldots,n\);” “\(\lambda\) majorizes \(\mu\), denoted by \(\lambda\succcurlyeq\mu\), if \(\lambda\succcurlyeq_w\mu\) and \(|\lambda|=|\mu|\).”
- **Variables and normalization (§§2.2, 1.2):** “Let \(\Lambda_n\) be the algebra of symmetric polynomials in \(n\) variables \(x=(x_1,\ldots,x_n)\) over the field \(\mathbb{Q}\).” “Throughout the paper, \(\mathbf{1}=\mathbf{1}_n:=(1,\ldots,1)\) (\(n\) times).”
- **Jack polynomials (§2.3):** “Then the Jack polynomial \(P_\lambda(\tau)\) and the Macdonald polynomial \(P_\lambda(q,t)\) can be defined as the unique polynomials satisfying:
  \[
  \langle P_\lambda(*),P_\mu(*)\rangle_*=0,\quad\lambda\ne\mu,\tag{2.9}
  \]
  \[
  P_\lambda(*)=\sum_{\lambda\succcurlyeq\mu}K_{\lambda\mu}(*)m_\mu,\quad K_{\lambda\lambda}=1;\tag{2.10}
  \]
  here \(*\) is \(\tau\) for Jack polynomials and \((q,t)\) for Macdonald polynomials.”
- **Parameter convention (§1.2.1):** “In what follows, we write Jack polynomials with parameter \(\tau=1/\alpha\), that is, our \(P_\lambda(x;\tau)\) is equal to Macdonald’s \(P_\lambda^{(1/\tau)}(x)\).”
- **Endpoint specializations (§1.2.1):** “monomial symmetric polynomials \(m_\lambda\) when \(\tau=0\)” and “elementary symmetric polynomials \(e_{\lambda'}\) when \(\tau=\infty\) (where \(\lambda'\) is the conjugate of \(\lambda\)).”
