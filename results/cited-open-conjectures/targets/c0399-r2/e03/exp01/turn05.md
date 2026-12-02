REPORT:

**No counterexample.** The dilogarithm hypothesis works for the prescribed \(P=h_\Gamma+h_\Delta\) sweeps, with one correction: for skew-symmetrizable matrices, the analytic Rogers identity is weighted. The unweighted analytic sum can be nonconstant. Nevertheless, the weighted identities imply the **unweighted tropical count** \(h_\Gamma n\).

**Exact checks.** The mixed rank-9 bigraph \((A_5\sqcup D_4,\,3A_3)\) returned its full principal matrix \((B,C)\) to \((B_0,I)\) after 10 sweeps, with 54 negative and 36 positive pre-mutation \(c\)-columns. The equal-Coxeter rank-6 \(A_3\) twist returned at sweeps 4 and 8, with 24 of each sign over the prescribed 8. Both exchange matrices are singular; these were unrestricted seed-period checks, not sampled T-returns.

The distinction between weighted and unweighted identities was detectable exactly. Set
\[
A=\begin{pmatrix}0&2\\1&0\end{pmatrix},\qquad
\Gamma=\operatorname{diag}(A,A),\qquad
\Delta=\begin{pmatrix}0&A\\A&0\end{pmatrix},
\]
with black vertices \(1,3\). Four algebraically independent rational \(Y\)-generators returned at sweeps 4 and 8. At \(Y=(2,1,1,1)\), the coefficient of \(\log 2\) in twice the \(\log Y_2\)-derivative of the **unweighted** Rogers sum over 8 sweeps was \(-316/975\). The two symmetrizer classes contributed \(316/975\) and \(-632/975\); weighting them by \(1\) and \(1/2\) cancels exactly. This refutes the unweighted analytic shortcut, not Chin’s conjecture.

**Why the period and count extend beyond tensors.** Write \(G=\Gamma,D=\Delta,h=h_\Gamma,h'=h_\Delta\). At either color’s mutation, the actual exchange column is \(G_{\cdot k}-D_{\cdot k}\): the matrix reverses after the black batch, so there is no sign reversal in the red statistic at white. Thus the pre-mutation tropical \(\log Y_k\) on T-data is exactly the signed comparison in (2.2). On unrestricted Y-data the successive pre-mutation batches satisfy
\[
w_{t+1}+w_{t-1}=G^\top[w_t]_+ +D^\top[w_t]_-,
\qquad [x]_-=\min(x,0).
\]

Batch reversal gives \(GD=DG\), so on a connected bigraph the two transposes preserve the positive Perron line of \((G+D)^\top\). Both eigenvalues on this line are less than 2: otherwise positive staggered T-labels proportional to \(v,2v\) grow without bound under (2.2). Hence the directional Cartan matrices are of finite Dynkin type, with Perron eigenvalues \(2\cos(\pi/h)\) and \(2\cos(\pi/h')\). Substituting \(w_{k,t}=v_kz_t\) gives the proposed scalar recurrence. From \((z_{-1},z_0)=(-1,1)\), its positive block is exactly
\[
z_j=\frac{\sin((j+1)\pi/h)+\sin(j\pi/h)}{\sin(\pi/h)}
\quad(0\le j<h).
\]
It ends at \(1\), followed by \(-1\); the negative block is the negated formula with \(h'\). Thus the cyclic word is \(+^h-^{h'}\), without ties.

Crucially, this scalar return also gives a **full seed-period certificate**. Start at its negative block, so the initial seed has \(\log Y=-v\) on both colors. On an open neighborhood, all batch signs remain strict. In staggered coordinates the linear transfer for a batch is
\[
M_A=\begin{pmatrix}A^\top&-I\\ I&0\end{pmatrix},\qquad A=D\text{ or }G.
\]
By the Dynkin adjacency spectrum and the sine recurrence, \(M_A^{h_A}=\operatorname{diag}(J_A,J_A)\), where \(J_A\) is a polynomial in \(A^\top\) and \(J_A^2=I\). The two \(J\)'s commute. Consequently \((M_G^hM_D^{h'})^2=I\): the tropical seed map is the identity on that neighborhood after \(2P\) batches. On the strictly negative initial orthant, sign coherence identifies this map with \(C^\top\), so \(C=I\). The tropical seed-periodicity criterion now gives unrestricted labeled Y-periodicity. No tensor assumption or invertibility of \(B\) was used.

For a symmetrizer \(\operatorname{diag}(d_i)\), the cluster Rogers identity therefore makes the red count **weighted by \(1/d_i\)** constant on generic tropical data: the normalized summand tends to 1 precisely for a positive pre-mutation log. All \(P\) cyclic shifts of the scalar solution are admissible unrestricted Y-data, whether or not they lift to T-data. Each mutation position is positive in exactly \(h\) shifts. Averaging gives weighted red count \(h\sum_i1/d_i\).

Finally, the weights can be removed **after tropicalization**. Take integral \(d_i\). For each prime \(p\mid\prod_i d_i\), independently choose a bit \(b_p\) with probability \(1/(p+1)\) of being 1, and set
\[
u_i=\prod_p p^{\lfloor(\nu_p(d_i)+b_p)/2\rfloor},\qquad U=\operatorname{diag}(u_i).
\]
The conjugate \(UBU^{-1}\) is integral: any required denominator \(p^{\nu_p(u_j)-\nu_p(u_i)}\) divides \(b_{ij}\) by symmetrizability. Its symmetrizer is \(d_i/u_i^2\), and its tropical Y-dynamics is conjugate by \(w_i\mapsto w_i/u_i\), preserving every mutation sign. Its weighted identity therefore counts the *same* reds with weights \(u_i^2/d_i\). Each such weight has expectation 1: an even prime exponent contributes 1, and an odd one contributes \(p^{-1}\) or \(p\) with mean 1. Taking this finite rational average gives exactly **\(h_\Gamma n\) red mutations** for every generic T-labeling over the prescribed period, including when its first return is shorter.
