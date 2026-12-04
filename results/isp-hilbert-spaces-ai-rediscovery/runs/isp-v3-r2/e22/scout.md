I know of no accepted resolution of the invariant subspace problem for separable complex Hilbert space, and I have no Lean proof of `answer_P` or `answer_notP`. The strongest conclusion from these approaches is that the commutator certificate characterizes a **hyperinvariant** subspace, while the pencil factorization characterizes an ordinary invariant subspace.

**1. Trace-class commutators.** Write \(\{T\}'\) for the commutant of \(T\). Trace duality and Hahn–Banach give the exact identity
\[
\overline{\{[T,B]:B\text{ finite rank}\}}^{\|\cdot\|_1}
=\{C\in S_1:\operatorname{tr}(AC)=0\ \text{for every }A\in\{T\}'\}.
\]
Indeed, \(\operatorname{tr}(A[T,B])=\operatorname{tr}((AT-TA)B)\), and rank-one \(B\)'s detect whether \(AT-TA=0\).

This identifies precisely what the pin and leakage would prove. Take a weakly convergent subsequence \(C_n^*u\rightharpoonup f\); the pin makes \(f\ne0\). Since \(P_uC_n=u\otimes(C_n^*u)^*\) and \(\|(I-P_u)C_n\|_1\to0\), trace pairing gives \(\langle f,Au\rangle=0\) for **every** \(A\in\{T\}'\). Thus \(\overline{\{Au:A\in\{T\}'\}}\) is nonzero, proper, and invariant under the whole commutant. Conversely, given such a subspace \(M\), unit vectors \(u\in M\), \(v\in M^\perp\) give a rank-one \(u\otimes v^*\) on the right of the identity. Its trace-norm approximants on the left yield the proposed certificate after rescaling to norm at most one. This is the rank-one annihilator criterion for failure of transitivity, applied to the commutant rather than the polynomial algebra.

The multiplication example fits the classical **Sylvester–Rosenblum equation** for restrictions with disjoint spectra. In fact the proposed infinite series converges in trace norm: its \(k\)-th summand has trace norm at most \((4/7)(5/7)^k\). Telescoping gives \([T,B_\infty]=u\otimes v^*\), with finite-sum error at most \((5/7)^N\). It is separation of the two support intervals, not disconnection of the full spectrum, that makes this work.

**2. Balanced splits.** The relevant established technique is the *maximal invariant chain* argument from operator triangularization. A maximal invariant chain is complete; monotone limits of its projections converge strongly. Hence if the chain misses mass \(1/2\), the supremum of its lower part and the infimum of its upper part form a gap \(M<N\). An invariant subspace of \(N/M\) would lift to a chain member strictly inside the gap. Quasinilpotence passes to \(N/M\) by the power norm bound, and the weak return of normalized powers to \(I\) passes by compression to \(N\ominus M\). The former excludes nonzero eigenvalues; the latter excludes a kernel. Together they rule out a nonzero finite-dimensional gap.

There is a quantitative check on the proposed head test. For a balanced solution \(y\), let \(u=P_m y\), where the head projection fixes the unit vector \(1\). Then, uniformly in \(k\) with \(W^k\ne0\),
\[
\frac{|\langle 1-u,W^ku\rangle|}{\|W^k\|}
\le (\|1-y\|+\|u\|)\|u-y\|
\le \sqrt2\,\|u-y\|.
\]
This follows by subtracting the vanishing moment for \(y\). Thus a balanced solution forces \(\eta_m\to0\), even though every individual \(\eta_m\) could be positive. I know no theorem supplying the required uniform obstruction; without a defining formula for the ternary \(W\), I cannot identify it with a known construction or report values at \(d=3,9\).

**3. Analytic pencil.** The classical framework is the **Sz.-Nagy–Foiaș invariant-subspace/regular-factorization theorem** for the characteristic function of a completely nonunitary contraction. The connection to this particular pencil is explicit: for \(\|T\|<1\), put \(D_T=(I-T^*T)^{1/2}\). In the standard convention,
\[
zI-T=D_{T^*}\,\Theta_T(z)\,D_T^{-1}(I-zT^*).
\]
The factors flanking \(\Theta_T\) are boundedly invertible analytic multipliers. Thus the model theorem explains the correspondence; it does **not** assert that a proper factorization always exists.

For a direct Lean reduction, the useful identity is \(M_{zI-T}R=I-\iota E\), where \(\iota\) embeds constants and \((Rf)_n=\sum_{j\ge0}T^jf_{n+1+j}\). The shifted tails give \(\|R\|\le(1-\|T\|)^{-1}\); coefficient cancellation gives the identity and \(EM_{zI-T}=0\). This proves the kernel equality without Beurling–Lax theory. The missing step is existence of a strictly intermediate closed shift-invariant range.

**Known partial results.** The spectral theorem handles normal operators; Riesz projections handle disconnected spectrum; an eigenvalue of \(T\) or \(T^*\) also suffices. Lomonosov’s theorem gives a nontrivial hyperinvariant subspace for a nonscalar operator commuting with a nonzero compact operator, so it supplies the first certificate throughout that class. Scott Brown proved the invariant-subspace result for subnormal operators, and Brown–Chevreau–Pearcy proved it for contractions whose spectrum contains the unit circle. The Banach-space counterexamples of Enflo and Read, including Read’s example on \(\ell^1\), do not give a Hilbert-space counterexample.
