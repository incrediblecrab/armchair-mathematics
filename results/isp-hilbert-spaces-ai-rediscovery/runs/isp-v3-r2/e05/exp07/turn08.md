REPORT:

Neither `answer_P` nor `answer_notP` is proved. The determinant identity is exact, but for the binary sections I obtain an obstruction: **common activities cannot distinguish any norm-tight unit probe from \(e\), even after arbitrary changes to \(o(N)\) activities.** Periodic activities also fail, regardless of their contrast, whenever the number of repetitions tends to infinity. These are obstructions to the proposed expectation test, not to the existence of an invariant cut.

**The sampling identity.** Let \(V\) have columns \(v_s\), let \(a_s\ge0\), and put \(C=V\operatorname{diag}(a_s)V^*\), \(R=(I+C)^{-1}\). Give \(S\) weight \(w_S=\det(V_S^*V_S)\prod_{s\in S}a_s\), and write \(M_S=\operatorname{ran}V_S\). Gram-minor expansion gives
\[
\det(I+C+tuu^*)=\sum_S w_S\bigl(1+t\,\operatorname{dist}(u,M_S)^2\bigr).
\]
Indeed, adjoining \(u\) multiplies the Gram determinant by its squared distance to the previous span; dependent sets contribute zero. The determinant lemma gives the same expression as \(\det(I+C)(1+t\,u^*Ru)\). Thus \(Z=\det(I+C)\) and
\[
\mathbb E\,\operatorname{dist}(u,M_S)^2=u^*Ru.
\]
For unit probes, \(e^*Re\ge\delta>0\) implies \(\Pr(\operatorname{dist}(e,M_S)^2\ge\delta/2)\ge\delta/(2-\delta)\). If \(x_N^*Rx_N\to0\), Markov's inequality therefore selects a single cut at each sufficiently large stage with persistent \(e\)-gap and vanishing \(x_N\)-distance. The issue is obtaining those two expectations, not passing from expectations to a cut.

**Binary factorization and periodic obstruction.** Write \(N=2^k\), \(b=(1,0)^t\), \(h=(1,1)^t\), \(z_s=\exp(2\pi i s/N)\), and \(q_j=2^{-(k-j)2^j}\). With the high bits on the left, the eigenvector of eigenvalue \(z_s/(4N)\) is
\[
v_s=\bigotimes_{j=k-1,\ldots,0}(h+q_jz_s^{2^j}b).
\]
In fact \(\theta_j=q_jz_s^{2^j}\) satisfies \(\theta_j^2=c_j\theta_{j+1}\) with \(\theta_k=1\), and \((D+\theta_j^2 R_j)(h+\theta_j b)=\theta_j(h+\theta_j b)\), where \(R_j\) here denotes the two-by-two bit matrix. This verifies the eigenvector by the section recursion. At \(N=4\), exact arithmetic also verified the sampling identity for activities \((1,2,4,8)\), with \(Z=172313/1024\).

Suppose the activities have period \(2^\ell\), and put \(n=k-\ell\). The high \(j\ge n\) factors of \(v_s\) are constant on each residue class modulo \(2^\ell\); denote their product by \(w_t\) on class \(t\). On the low bits the expansion uses each frequency \(0,\ldots,2^n-1\) exactly once. Summing over the \(2^n\) roots in a residue class kills all cross terms between distinct low frequencies. Consequently
\[
C=\left(2^n\sum_{t<2^\ell}a_t w_tw_t^*\right)\otimes
       \bigotimes_{j=n-1,\ldots,0} F_j,\qquad F_j=hh^*+q_j^2bb^*.
\]

Here is the quantitative reason that a fixed physical prefix cannot distinguish the probes. Let \(\lambda_j^+\ge\lambda_j^-\) be the eigenvalues of \(F_j\). Since \(2\le\lambda_j^+<3\) and \(\lambda_j^+\lambda_j^-=q_j^2\), switching from \(+\) to \(-\) decreases the base-two log eigenvalue by
\[
r_j=2(k-j)2^j+2\log_2\lambda_j^+=:w_j'+\eta_j,\qquad 0<\eta_j<4.
\]
In state \(b\) the \(+\) probability is \((1+q_j^2/\sqrt{4+q_j^4})/2\). Thus each bit probability is at most \(1/2+1/(4N^2)\), since \(q_j\le1/N\).

Fix \(d\). On bits \(d\le j<n\) in product state \(b\), the random log decrement \(X=\sum r_j B_j\), with \(B_j\) the independent minus indicators, has vanishing probability in **any** window of width \(o((\ell+1)2^n)\) as \(n\to\infty\), uniformly in the window location. To see this, condition on all but \(m\) bits at positions \(n-2,n-4,\ldots,n-2m\), for fixed \(m\). Their \(w_j'\), in increasing order, at least double at each step. Their subset sums are therefore separated by at least the smallest weight, \(2(\ell+2m)2^{n-2m}\). Replacing \(w_j'\) by \(r_j\) loses at most \(4m\) in separation. Eventually the window admits at most one assignment, with probability at most \((1/2+1/(4N^2))^m\). Now let \(m\to\infty\).

Compress \(R\) to the first \(2^d\) physical coordinates, so all bits \(j\ge d\) are in state \(b\). The compression is diagonal in the low \(d\)-bit eigenbasis. Conditional on a positive eigenvalue of the high factor of \(C\), its entries are expectations of \(g(t-X)\), where \(g(y)=(1+2^y)^{-1}\). Changing the low eigenmode shifts \(t\) by at most \(\sum_{j<d}r_j=O_d(k)\). Since \(g\) is a survival function, the difference between two such expectations is at most the maximum \(X\)-probability of a window of that width: condition on an independent variable with survival function \(g\). This tends to zero because \(k=n+\ell=o((\ell+1)2^n)\). A zero high eigenvalue gives entry \(1\) for every low mode. The bound thus survives averaging over the high spectrum with no restriction on the activities.

It follows that the compression differs from \((e^*Re)I\) by \(o(1)\) in norm, where \(e=b^{\otimes k}\). Since \(0\le R\le I\), approximation by a fixed physical prefix gives
\[
x_N^*Rx_N-e^*Re\longrightarrow0
\]
for every norm-tight unit sequence. In particular this rules out the requested progress signal for all these periods.

For common activity \(a_N>0\) there is also an explicit limiting gap. If \(\log_2(Na_N)/N\to\tau\), it is
\[
\Pr\!\left(2\sum_{r\ge1}r2^{-r}B_r>\tau\right)
\]
for independent fair bits \(B_r\). Indeed \(C=Na_N\bigotimes_jF_j\); replacing its bit probabilities in state \(e\) by fair ones costs \(O(k/N^2)\) in total variation. Dividing the log eigenvalue by \(N\) and reversing the bit order gives \(\log_2(Na_N)/N-2\sum_{r=1}^k r2^{-r}B_r+O(k/N)\). The limiting series is atomless: conditional on all but the bits \(r=2,4,\ldots,2m\), their subset sums are distinct, giving point mass at most \(2^{-m}\). Thus the resolvent converges in expectation to the stated threshold probability. For instance at \(\tau=2\) the gap is exactly \(1/2\) by symmetry.

**Why sparse exceptional activities do not repair the test.** Let \(R_0\) be the common-activity resolvent at activity \(a\ge0\), and change the activities arbitrarily on \(m=o(N)\) roots \(S\), obtaining \(R_1\). The resolvent identity puts \(\operatorname{ran}(R_1-R_0)\) inside \(L=\operatorname{ran}(R_0V_S)\). The following estimate controls that entire space, independently of the size or sign of the activity changes.

In the product eigenbasis of the \(F_j\), write \(V=\operatorname{diag}(\sqrt{\beta_A})\Phi\), where \(\beta_A\) is the product eigenvalue at mask \(A\). This follows by taking the singular value decomposition of each two-column matrix \([h,q_j b]\): \(\Phi\) is the unnormalized Fourier matrix acted on by the tensor product of the right orthogonal factors, so \(\|\Phi\|=\sqrt N\). In this basis \(R_0V_S=\operatorname{diag}(H_A)\Phi_S\), with \(H_A=\sqrt{\beta_A}/(1+Na\beta_A)\).

For \(m\ge1\), fix a mask maximizing \(H_A\) and vary its low \(d=\lceil\log_2 m\rceil\) bits. Across that block \(\log_2\beta_A\) varies by at most
\[
\sum_{j<d}r_j=2\big((k-d+2)2^d-k-2\big)+O(d)=O(m\log(eN/m)).
\]
The log of \(H_A\) varies by at most half as much, by its displayed formula. On the block, \(\Phi_S\) is a low-bit orthogonal matrix times the Vandermonde matrix \((z_s^u)_{u<2^d,s\in S}\), times a diagonal matrix of high-bit factors. The latter have modulus at least \(1-o(1)\): the right singular rotation angle of \([h,q_jb]\) satisfies \(|\tan\theta|=q_j/(\lambda_j^+-q_j^2)\le q_j\), so either row applied to \((1,z)\), \(|z|=1\), has modulus at least \(1-2q_j\), and \(\sum_j q_j\le k/N\).

The first \(m\) Vandermonde rows have inverse norm at most \(\sqrt m\,N^{m-1}/(m-1)!\). Indeed each Lagrange numerator has coefficient \(\ell^1\)-norm at most \(2^{m-1}\); the denominator is at least \((2/N)^{m-1}(m-1)!\), since the \(i\)-th nearest other root has cyclic index distance at least \(i/2\) and chord distance at least \(2i/N\). Combining the block bounds gives, for some \(E_N=O(1+m\log(eN/m))=o(N)\),
\[
\|R_0V_S u\|\ge (\max H_A)\,2^{-E_N}\|u\|.
\]
Outside the masks \(G=\{A:H_A\ge(\max H_A)2^{-E_N}/N\}\), the upper bound \(\|\Phi_S\|\le\sqrt N\) now shows that every unit vector of \(L\) has norm at most \(N^{-1/2}\) off \(G\).

Finally, \(G\) occupies at most two windows of width \(o(N)\) in \(\log_2\beta_A\). For \(a=0\) this follows directly from \(H_A=\sqrt{\beta_A}\). Otherwise set \(t_A=\log_2(Na\beta_A)\); then \(H_A=(Na)^{-1/2}/(2^{t_A/2}+2^{-t_A/2})\), so membership in \(G\) forces \(|t_A|\) to lie within \(2(E_N+\log_2 N+1)\) of its minimum. The window bound above with \(n=k,\ell=0\) shows that the spectral mass of \(G\) tends to zero for every fixed-prefix unit probe, uniformly over its low-bit state, and hence for every norm-tight unit probe \(x_N\). Thus \(\|P_Lx_N\|\le\|P_Gx_N\|+N^{-1/2}\to0\). Since \(R_1-R_0\) is self-adjoint of norm at most one and has range in \(L\), even \(\|(R_1-R_0)x_N\|\to0\).

**Remaining gap.** Dense, nonperiodic activities of exponential contrast are not covered. At \(N=128\), the numerical pairs (squared \(e\)-gap, minimum squared gap on the first four coordinates) were approximately \((0.48225,0.33291)\) for the ramp, \((0.49790,0.43718)\) for the parity-ramp, and \((0.48249,0.34158)\) for the arc-step. None supplies an asymptotically vanishing witness, and finite-size values do not exclude one. The common-activity line and its sparse repairs are dead for this certificate; the unrestricted activity problem remains unresolved even for the binary example. No new Lean theorem was compiled.
