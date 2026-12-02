**I don’t have a certified counterexample.** The most useful pre-existing construction I know for these tests is the Haglund–Haiman–Loehr (HHL) filling formula: the first hypothesis needs only **three-letter fillings**, and the third needs only **binary fillings with at most four 2s**. Both give exact bivariate numerators before choosing \(k\).

The common reduction uses Macdonald’s *Symmetric Functions and Hall Polynomials* (2nd ed., 1995). Write \(H_\lambda[X;q,t]=J_\lambda[X/(1-t);q,t]\), \(b_\mu(t)=\prod_{r\ge1}\prod_{j=1}^{m_r(\mu)}(1-t^j)\), and \(s_\alpha=\sum_\beta K_{\alpha\beta}(t)P_\beta(t)\). Then the numerator in the question is exactly
\[
N_{\lambda\mu}
=b_\mu(t)\sum_{\nu\unlhd\mu}(K(t)^{-1})_{\mu\nu}\,[s_\nu]H_\lambda.
\]
Indeed, plethystic substitution by \(X/(1-t)\) is self-adjoint for the ordinary Hall product, so \(\langle J_\lambda,Q'_\mu\rangle=\langle H_\lambda,Q_\mu\rangle\). This fixes both the direction of the inverse Kostka matrix and the factor \(b_\mu\).

1. **Large \(k\), sizes 8 and 9.** Both targets have \(\mu_1=3\), so every \(\nu\unlhd\mu\) has \(\ell(\nu')\le3\). Consequently all the needed \([s_\nu]H_\lambda\) are recoverable from the three-variable polynomial
   \[
   (\omega H_\lambda)[X_3]=q^{n(\lambda')}\widetilde H_\lambda[X_3;q^{-1},t].
   \]
   The HHL formula (*A Combinatorial Formula for Macdonald Polynomials*, 2005) computes the right side with \(3^8=6561\) or \(3^9=19683\) fillings. Multiply by \(\prod_{i<j}(x_i-x_j)\) and extract \(x^{\nu'+(2,1,0)}\) to obtain the Schur coefficient. A useful simplification specific to **both** targets is \(b_\mu=(1-t)^4(1+t)\): after removing \(b_\mu\) from \(N\), the exact sign test uses denominator \((1-t)^{n-4}\), not \((1-t)^n\). Separation of the \(q\)-degrees alone still does not certify a sign.

2. **Single-row source, staircase targets.** The classical principal specialization of Schur functions gives an independent check on the proposed strip recurrence, including any negative coefficient at an intermediate target. For \(\lambda=(n)\), the one-row Cauchy identity gives
   \[
   [s_\nu]H_{(n)}
   =(q;q)_n s_\nu[1/(1-q)]
   =q^{n(\nu)}\frac{(q;q)_n}{\prod_{u\in\nu}(1-q^{h(u)})}.
   \]
   Thus only ordinary inverse Kostka–Foulkes entries and the \(q\)-hook formula are needed. For the three stated staircases \(b_\mu=(1-t)^4\) exactly. This route shares no horizontal-strip weight calculation with the recurrence, making it a useful independent certificate.

3. **Two-column targets.** Macdonald duality identifies the proposed \(G(z)\) with \((\omega H_\lambda)[1+z]\). Hence HHL gives the particularly small exact sum
   \[
   [z^d]G(z)=
   \sum_{\substack{S\subseteq\lambda\\|S|=d}}
   q^{\,n(\lambda')-\mathrm{inv}(F_S)}t^{\mathrm{maj}(F_S)},
   \qquad F_S(u)=\begin{cases}2&u\in S,\\1&u\notin S.\end{cases}
   \]
   Even for size 21, all five coefficients together need only \(\sum_{d=0}^4\binom{21}{d}=7547\) fillings. At \(d=0\) the formula gives \(q^{25}\) and \(q^{50}\) for the two sources respectively, reproducing the stated pure-column normalization. For \(i\le4\), \([z^i](1-z)G(z)=[s_{(2^i,1^{n-2i})}]H_\lambda\), so the small inverse Kostka block above also provides an alternative to the proposed Pieri inversion.

The \(d=0\) check supports the normalization, not positivity for \(i>0\). None of these reductions by itself determines the sign of a new normalized coefficient.
