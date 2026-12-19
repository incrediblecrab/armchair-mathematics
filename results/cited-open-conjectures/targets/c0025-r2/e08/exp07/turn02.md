REPORT:

**No counterexample occurs in this family.** For \(\mathrm{PSU}_7(2^f)\) on nonsingular Hermitian lines, \(f\ge2\), the derangement proportion decreases strictly to \(103/280\). Thus every member exceeds \(89/325\) by more than
\[
\frac{103}{280}-\frac{89}{325}=\frac{1711}{18200}.
\]
At \(q=4\), the action has degree \(13{,}422{,}592\) and exact proportion \(\delta(4)=2988472801626593443/7173563711540428800\).

**Exact count.** A fixed nonsingular line must have a norm-one eigenvalue. For such an eigenvalue \(\lambda\), the eigenspace \(E=\ker(g-\lambda I)\) has \(E^\perp=\operatorname{im}(g-\lambda I)\). Hence the rank of the Hermitian form on \(E\) equals the number of size-one Jordan blocks: precisely those blocks contribute to \(E/(E\cap E^\perp)\). A nonsingular eigenline exists exactly when this rank is positive. Since \(7\nmid 2^f+1\), every full-unitary matrix has a scalar multiple of determinant one, without changing its action on lines.

For each partition \(\pi\) of size at most seven, with part multiplicities \(m_r\) and conjugate partition \(\pi'\), I used the reciprocal unitary centralizer weight
\[
w_\pi=q^{-\sum_j(\pi'_j)^2}
\prod_r\prod_{i=1}^{m_r}(1-(-q)^{-i})^{-1}.
\]
Let \(A=\sum_\pi w_\pi t^{|\pi|}\) and let \(B\) omit partitions containing a part \(1\). Replacing \(A\) by \(B\) for each of the \(q+1\) norm-one eigenvalues in the unitary class sum gives
\[
\delta(q)=[t^7]\frac{(B/A)^{q+1}}{1-t}.
\]

**All-parameter certificate.** Write the resulting rational function as \(P/Q\) in lowest terms, with \(Q\) positive for \(q\ge4\). Both polynomials have degree 31. After substituting \(q=4+y\), **all 32 coefficients** of \(325P-89Q\) are strictly positive. Independently, all 61 coefficients of \(P'Q-PQ'\) after the same shift are strictly negative, certifying the decreasing trend; the leading-coefficient ratio of \(P\) to \(Q\) is \(103/280\). This rules out the proposed action for every \(f\ge2\), without settling Question 2.24 for other actions.
