REPORT:
A bounded rectangle score for a nonzero polynomial limit forces **the \(\ell^2\)-corner map \(C\mapsto[C_{22}]\) into the Calkin algebra to be injective on the entire commutant of \(S\)**. In particular, an invariant-subspace-free \(S\) whose \(\ell^2\) corner is polynomially compact cannot furnish the proposed witness. Its scores diverge for every nonzero polynomial limit, even without the rate condition \(\sqrt{m_n}\eta_n\to0\).

To see this, write \(A_n=p_n(S)\to A\ne0\) on \(\ell^1\oplus\ell^2\), and let \(G_n=(A_n)_{11}\), \(G=A_{11}\). These are corners of the actual operators, not polynomials of their corners. First suppose \(G\) is noncompact. Then
\[
d=\inf_r\sup_i\sum_{j>r}|G_{ji}|>0,
\]
since otherwise finite-row truncations would converge to \(G\) in operator norm. For every \(k\), choose distinct columns \(i_1,\ldots,i_k\) and disjoint finite row intervals \(E_1,\ldots,E_k\) such that \(\sum_{j\in E_s}|G_{ji_s}|>d/2\). At each step, start the next tail beyond all previous intervals and far enough that every previously chosen column has tail mass below \(d/2\). Some column has tail mass greater than \(3d/4\), so a finite interval captures more than \(d/2\) from that new column.

Once \(m_n\) contains these rows and columns, use the probability assigning \(1/k\) to each chosen column. Keeping just the \(i_s\) contribution on \(E_s\) gives
\[
L_{m_n}(G_n)\ \ge\ \frac1{\sqrt{k}}\sum_{s=1}^k\sum_{j\in E_s}|(G_n)_{ji_s}|
\ \ge\ \sqrt{k}\bigl(d/2-\|G_n-G\|_{1\to1}\bigr).
\]
Thus the liminf is at least \(\sqrt{k}\,d/2\) for every \(k\). In particular, even a bounded subsequence of scores forces \(A_{11}\) to be compact.

Now every upper-right block \(\ell^2\to\ell^1\) is compact: bounded sequences have weakly convergent subsequences in \(\ell^2\), and weak convergence in \(\ell^1\) implies norm convergence. Consequently \(\rho_2(C)=[C_{22}]\) is an algebra homomorphism, since the cross term \(C_{21}D_{12}\) in \((CD)_{22}\) is compact. If a nonzero \(C\) commuting with \(S\) belonged to \(\ker\rho_2\), then the right column of \(C\) would be compact. The top row of \(A\) is also compact when the scores have a bounded subsequence. Block multiplication therefore makes \(CA\) compact. Both \(C\) and \(A\) commute with \(S\) and are injective, since their kernels are proper closed invariant subspaces. Hence \(CA\) would be a **nonzero compact operator commuting with \(S\)**, contradicting Lomonosov’s theorem.

Finally, if \(q(S_{22})\) is compact for a nonzero polynomial \(q\), then \(\rho_2(q(S))=0\). But \(q(S)\ne0\): each factor \(S-\lambda I\) is nonzero because \(S\) is nonscalar, and injective by the same kernel argument. This proves the claimed exclusion.

This is an analytic obstruction, not a Lean certificate. It rules out a class of candidates but does not produce an actual \(S\) with faithful \(\rho_2\) and a nonzero limit passing the rectangle test. That case remains open here; neither `answer_P` nor `answer_notP` is proved.
