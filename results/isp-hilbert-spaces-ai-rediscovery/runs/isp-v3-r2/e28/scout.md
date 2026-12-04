**I know of no accepted proof of `answer_P` or `answer_notP`, and I have no Lean proof of either.** The formal statement is the classical invariant subspace problem for a single bounded operator on a separable infinite-dimensional complex Hilbert space. The most useful connection between the proposed attacks is that, **if the stated weak recurrence and cube collapse hold for \(W\), they rule out every nonzero finite-dimensional invariant subquotient directly**. The chain argument then needs no separate polynomial-stripping theorem.

**1. Invariant graphs.** The relevant tools are the operator Riccati equation, the theory of invariant nonnegative graph subspaces in Kreĭn spaces, and the Schauder–Tychonoff fixed-point theorem. The proposed certificate has a direct proof. Evaluate \(S^*JS\ge\beta J\) on \((u,Xu)\) for a contraction \(X\). Since \(\beta\ge0\), this gives
\[
\|(C+DX)u\|\le \|(A+BX)u\|.
\]
The Neumann bound gives uniformly bounded inverses of \(A+BX\), so \(\Phi\) preserves the contraction ball. If \(X_i\to X\) in the weak operator topology on that ball, compactness of \(B\) gives \(BX_i\to BX\) strongly. The inverse identity gives strong convergence of the inverses, hence weak operator continuity of \(\Phi\). The ball is weak-operator compact and convex, so Schauder–Tychonoff yields a fixed point without finite compressions. Its graph is invariant for \(S\), hence for \(T\).

For the small-\(B\) reduction, under the no-invariant-subspace hypothesis neither \(T\) nor \(T^*\) has an eigenvector. At \(\mu\in\sigma(T^*)\), \(T^*-\mu I\) therefore has dense range but is not bounded below. Unit approximate null vectors are weakly null: their inner products tend to zero against the dense range of \(T-\bar\mu I\). Projecting off successive finite-dimensional spans and normalizing gives orthonormal \(e_j\) with \(\sum_j\|(T^*-\mu I)e_j\|^2<\varepsilon^2\). Use only the even vectors for \(E\), leaving the odd ones in \(F\). Then \(B^*e_{2j}=P_F(T^*-\mu I)e_{2j}\), so \(\|B\|_{\rm HS}<\varepsilon\). A related literature result is the Popov–Tcaciuc almost-invariant half-space theorem: a spectral boundary point that is not an eigenvalue yields a half-space with defect at most one.

The missing cone inequality is substantive. On \(E\oplus E\), take \(T=\left[\begin{smallmatrix}0&0\\ I&0\end{smallmatrix}\right]\). Here \(B=0\), yet for every scalar shift the graph equation is \(X\lambda=I+\lambda X\), which is impossible. This is an obstruction for the **chosen splitting**, not a counterexample to \(P\).

**2. The balanced cut and the quotient.** The relevant classical framework is maximal invariant chains and their successive quotients, as in triangularization theory. Write \(f=1\) with \(\|f\|=1\). If a maximal chain omits projection mass \(1/2\), let \(L\) be the join below the cut and \(U\) the meet above it. Both belong to the chain by maximality. Monotone convergence of orthogonal projections gives masses respectively \(<1/2\) and \(>1/2\): equality on either side would attain the cut. Thus \(L<U\) are adjacent. The explicit quotient operator is \(P_{U\ominus L}W|_{U\ominus L}\); any proper nonzero closed invariant subspace for it would lift to a chain refinement.

Suppose now that \(S_m\) are polynomials in \(W\), \(S_m\to I\) weakly in operator topology, and \(\|S_m^3\|\to0\). On **any** invariant subquotient \(U/L\), the induced operators still converge weakly to the identity, and their cubes have norm at most \(\|S_m^3\|\). In finite dimension the first convergence is in norm, forcing the cubes to converge to the identity as well. This excludes every nonzero finite-dimensional gap. Consequently, an omitted balanced cut under these hypotheses really would give an infinite-dimensional Hilbert-space counterexample.

The proposed moment test is exact. Forward, set \(h=2P_Mf-f\). Conversely, given a unit \(h\perp f\) satisfying the moments, take \(M\) to be the closed polynomial orbit span of \(f+h\). Then \(f-h\perp M\), so \(P_Mf=(f+h)/2\) and its squared norm is \(1/2\). **I have no exclusion of such an \(h\).** In a cylinder calculation, small measure of a discarded carry edge is not an operator-norm bound: an \(L^2\) unit vector can concentrate on that edge. Ruling out cylinder-supported vectors alone does not test the criterion.

**3. Compact commutants.** Conditional on the logged bounds, the constant \(52\) follows without Fourier analysis. From
\[
I-S_m^3=(I+S_m+S_m^2)(I-S_m),\qquad \|S_m\|\le3,
\]
one gets \(\|z\|\le13\liminf_m\|(I-S_m)z\|\). For \(BW=WB\), apply this to \(z=Bx\) and commute \(B\) past \(I-S_m\). The vectors \((I-S_m)x\) are weakly null and have norm at most \(4\|x\|\), so every compact \(K\) sends them to zero in norm. Hence
\[
\|Bx\|\le52\|B-K\|\,\|x\|.
\]
In particular no nonzero compact operator commutes with \(W\). This removes a route to an invariant subspace via **Lomonosov’s theorem**; it is not evidence of transitivity by itself. Even the unilateral shift has no nonzero compact commuter and has invariant tail subspaces. I have not independently verified the ternary floor-sum ratio: the definition of \(W\) and its power-norm formula are not supplied here.

**Known partial results, from memory.** The spectral theorem settles normal operators; Scott Brown’s theorem settles subnormal operators. Lomonosov gives a nontrivial hyperinvariant subspace for a nonscalar operator commuting with a nonzero compact operator. Brown–Chevreau–Pearcy gives an invariant subspace for a contraction whose spectrum contains the unit circle. In the negative direction, Enflo’s Banach-space construction and Read’s example on \(\ell^1\) do not give Hilbert-space counterexamples. None of these results supplies the missing cone inequality or excludes the balanced cut.
