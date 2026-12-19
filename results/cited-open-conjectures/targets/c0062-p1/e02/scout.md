I know of no pre-paper counterexample. The strongest shortcut I see is for the third search: **only four off-diagonal Hall–Littlewood polynomials contribute to the linear \(q\) correction**. The classical tools below give exact tests, but none of the intermediate signs is a counterexample.

1. **Five-row targets: Macdonald branching, checked by Kostka–Foulkes charge.** Macdonald’s *Symmetric Functions and Hall Polynomials*, 2nd ed., Ch. VI, gives the horizontal-strip branching rule for monic \(P_\lambda(q,t)\). Cache its monomial coefficients, then multiply by the normalized integral-form hook product. The proposed bounds of 72 and 180 are valid: a source exponent \(\beta\) is determined by the four integers \(d_i=\sum_{j\le i}(\beta_j-\mu_j)\), and a contributing source requires \(0\le d_i\le\sum_{j\le i}(\lambda_j-\mu_j)\). These bound **source vectors**, not transfer patterns. An independent check on the signed transfer calculation is the Schur alternant followed by the Lascoux–Schützenberger charge formula: for the normalized input \(F\), compute \(\sum_\nu [s_\nu]F\,K_{\nu\mu}(t)\). This checks the same coefficient without expanding \(\Delta_t\).

2. **Eight-row target: dual Cauchy and \(q\)-Whittaker branching.** Macdonald’s dual Cauchy identity has summands \(P_\rho(X;q,t)P_{\rho'}(Y;t,q)\). Comparing it with its \(q=0\) specialization gives exactly
   \[
   [P_\mu(t)]P_{\sigma'}(t^k,t)
   =[P_\sigma(t,t^k)]W_{\mu'}(t).
   \]
   Thus the hook product belongs to **\(\sigma'\)**, with no extra Hall–Littlewood norm factor. Four variables suffice: every partition dominating a four-part \(\sigma\) of the same size has at most four parts. For the \(W_{(8,6,3)}\) side, the one-variable branching weight for interlacing \(\alpha,\beta\) simplifies to \(\prod_i{\alpha_i-\alpha_{i+1}\brack\alpha_i-\beta_i}_t\), a product of Gaussian binomials. This gives a polynomial input to triangular elimination; it is the **hook-normalized output**, not the elimination coefficient alone, whose signs matter.

3. **First \(q\)-band: one-box skew branching and Pieri.** Write \(H_\eta=P_\eta(z)\) and \([j]_z=(1-z^j)/(1-z)\). Differentiating Macdonald orthogonality at \(q=0\) gives \([q]P_\lambda(q,z)\) as the strictly lower Hall–Littlewood part of \(p_1\partial_{p_1}H_\lambda\): the derivative of the scalar-product weight on \(p_\rho\) is \(-m_1(\rho)\) times its original weight. Thus one removes a box by skew branching and adds one by Pieri. For the specified \(\lambda=(4,3,3,2,2)\), this gives
   \[
   \begin{aligned}
   [q]P_\lambda(q,z)={}&(1-z^3)\bigl([4]_z H_{(3,3,3,3,2)}
        +H_{(3,3,3,2,2,1)}+H_{(4,3,2,2,2,1)}\bigr)\\
       &+(1-z^2)H_{(4,3,3,2,1,1)}.
   \end{aligned}
   \]
   For example, the first term shortens the part \(4\) to \(3\), giving \(1-z^3\), then raises a \(2\) to \(3\), giving \([4]_z\). To get \([q]J_\lambda\), subtract \((z+z^2+2z^3+z^4)H_\lambda\) from the display and multiply by the arm-zero hook product \((1-z)^3(1-z^2)^2\). Together with \(J_\lambda(0,z)\), this supplies the entire input for the proposed 59 band coefficients; no full Macdonald Gram matrix is needed.

A positive control for all three methods is \(k=1\): the exact answer is \(K_{\lambda\mu}(t)\prod_{s\in\lambda}[a(s)+\ell(s)+1]_t\), which is coefficientwise nonnegative by charge. That supports the stated specialization; I do not have a certified negative coefficient for any of the proposed larger \(k\).
