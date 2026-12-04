REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained a necessary condition for the proposed sparse splitting: if \(\alpha=\bar\mu\) is the selected spectral point of \(T\) and the essential spectrum of \(T\) is connected, then the cone inequality for \(S=T+\lambda I\) forces
\[
\boxed{\ \|T+\lambda I\|_{\mathrm{ess}}=|\alpha+\lambda|.\ }
\]
This rules out **every** sparse approximate-eigenvector splitting and **every** shift for the ternary \(W\) in the research log.

**The fixed-point certificate works.** For a contraction \(X:E\to F\), evaluate \(S^*JS\ge\beta J\) on \((u,Xu)\). Since \(\beta\ge0\), this gives \(\|(C+DX)u\|\le\|(A+BX)u\|\). The Neumann bound \(\|A^{-1}\|\|B\|<1\) supplies uniformly bounded inverses \(R_X=(A+BX)^{-1}\), so \(\Phi(X)=(C+DX)R_X\) is a contraction. If \(X_n\to X\) in the weak operator topology on the ball, compactness of \(B\) gives \(BX_n\to BX\) strongly. The identity \(R_{X_n}-R_X=R_{X_n}B(X-X_n)R_X\) gives strong convergence of the inverses. Thus \(\Phi(X_n)\to\Phi(X)\) in the weak operator topology.

Take increasing finite-dimensional projections \(P_n,Q_n\) on \(E,F\) converging strongly to the respective identities. Brouwer gives a fixed point \(X_n\) of \(X\mapsto Q_n\Phi(X)P_n\) on the compressed contraction ball, extending compressed maps by zero. Separability gives a weak-operator convergent subsequence. On pairs of vectors in the unions of the finite sections, the fixed-point identity passes to the limit; density gives \(X=\Phi(X)\). Hence \(X(A+BX)=C+DX\). Its closed graph is invariant for \(S\), thus for \(T\); it is nonzero because \(E\ne0\) and proper because it misses every \((0,v)\) with \(v\ne0\).

**The sparse splitting gives more than compact \(B\).** Under the no-invariant-subspace hypothesis neither \(T\) nor \(T^*\) has an eigenvector. For \(\mu\in\sigma(T^*)\), \(L=T^*-\mu I\) has dense range but is not bounded below, since otherwise it would be invertible. Unit approximate null vectors \(v_n\) are weakly null: their pairings against \(\operatorname{ran}L^*\) tend to zero, and that range is dense. Projecting \(v_n\) off any fixed finite-dimensional span therefore changes it by \(o(1)\) in norm. Successive projection and normalization give orthonormal \(e_j\) with \(\sum_j\|Le_j\|^2<\varepsilon^2\). Take \(E\) spanned closedly by the even vectors, leaving the odd ones in \(F\). Then \(LP_E\), and hence its adjoint \(P_E(T-\alpha I)\), has Hilbert–Schmidt norm less than \(\varepsilon\). In particular \(\|A-(\lambda+\alpha)I\|,\|B\|<\varepsilon\), so \(|\lambda+\alpha|>2\varepsilon\) suffices for the inverse bound.

**Why the essential-norm condition is necessary.** In the Calkin algebra put \(p=[P_E]\), \(t=[T-\alpha I]\), \(\tau=\lambda+\alpha\), and \(s=t+\tau1\). The splitting gives \(pt=0\) and \(p\ne0\). Compress the cone inequality \(s^*(2p-1)s\ge\beta(2p-1)\) first by \(p\), then by \(t\). Using \(ps=\tau p\) and \(pst=0\) gives
\[
(tp)^*(tp)\le (|\tau|^2-\beta)p,\qquad
(st)^*(st)\le\beta\,t^*t .
\]
Thus \(\sqrt\beta\le|\tau|\). If \(t=0\), the claimed norm identity is immediate. Otherwise represent the Calkin algebra faithfully on a Hilbert space \(K\). The subspace \(L_0=\overline{tK}\) is nonzero and proper, since \(pt=0\). The second inequality gives \(\|s|_{L_0}\|\le\sqrt\beta\). If \(\sqrt\beta<|\tau|\), then \(t|_{L_0}=s|_{L_0}-\tau I\) is invertible by Neumann’s lemma. But \(t\) has block form \(\left[\begin{smallmatrix}t|_{L_0}&*\\0&0\end{smallmatrix}\right]\), so its spectrum is \(\{0\}\cup\sigma(t|_{L_0})\): zero belongs because the range is not dense, and off zero the block invertibility test applies. This spectrum is disconnected, contrary to the hypothesis. Hence \(\beta=|\tau|^2\). Now \(s^*ps=|\tau|^2p\), so the cone inequality reduces to \(s^*s\le|\tau|^2 1\). Since \(ps=\tau p\), equality of norms follows.

Connected essential spectrum is necessary for a hypothetical counterexample: disconnected spectrum gives a nontrivial Riesz projection, and a Fredholm \(T-zI\) would be invertible because it has closed range and both its kernel and its adjoint kernel vanish. Thus its essential and ordinary spectra coincide.

**Consequence for \(W\).** Its essential spectrum is \(\{0\}\) by quasinilpotence. Its Calkin image \(w\) is nonzero: a nonzero weighted translation on nonatomic Haar space is not compact, as witnessed by normalized indicators of disjoint sets on which the weight is bounded away from zero. The necessary condition would give \(\|\lambda1+w\|\le|\lambda|\), hence
\[
w^*w+\bar\lambda w+\lambda w^*\le0 .
\]
Conjugation by the ternary character sends \(w\) to \(\zeta w\) for a primitive cube root \(\zeta\). Averaging the three conjugate inequalities gives \(w^*w\le0\), a contradiction. Thus the cone step is impossible for this operator with the proposed splitting. This does not exclude other invariant subspaces of \(W\), and the existence of a suitable splitting for an arbitrary hypothetical counterexample remains unproved.
