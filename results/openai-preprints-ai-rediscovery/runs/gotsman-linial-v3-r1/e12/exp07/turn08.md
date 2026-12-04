REPORT:

Neither `answer_P` nor `answer_notP` is proved. The active-orientation test does give the proposed exclusion bound: for every nonzero multilinear \(q\), if \(\rho=\Pr(q(X)\ne0)\) and \(r\) is the VC dimension of its derivative orientations on active inputs, then
\[
\boxed{\displaystyle \frac B\rho\le 40\sqrt{n\bigl(r+\log(2/\rho)\bigr)}.}
\]
The bound is a paper result with Lean-checked components. It rules out divergent normalized scores when \(r=O(d^2)\). That condition is not automatic: even at \(2^d\rho=4\), the ratio \(r/d^2\) can be arbitrarily large while the score remains small.

**Lean status.** The exact `sorry`-free Lean sources are the submitted blocks in turns 2, 3, 6, and 7, each of which exited 0. Turn 2 proves the endpoint identity and active majorization, including:
```lean
theorem vcTotalFlux {n : ℕ} (q : Cube n → ℝ) :
    (∑ i : Fin n, ∑ x : Cube n, vcExit (q x) (q (flipAt i x))) =
      ∑ x : Cube n, vcG (q x) *
        ∑ i : Fin n, cubeCoord x i * thresholdSign (vcSlope q i x) := by
  simp_rw [vcEdgeFlux, Finset.mul_sum]
  exact Finset.sum_comm
```
Turn 3 proves `vcShatterIndependent`, `vcLinearShatterBound`, and `vcPencilShatterBound`. Turn 6 proves the bounded-differences and conditioning estimates `vcCubeLaplace` and `vcConditionalMean`. Turn 7 proves the Rademacher moment and finite-family estimates `vcRadMGF` and `vcMassartStep`. The VC packing and chaining argument below was not compiled in Lean. The Lean search for the determinant update identity timed out; `vcPencilShatterBound` proves the dimension bound **given** the linear-feature representation, not the determinant identity itself.

**Derivation of the exclusion test.** Write \(g=\operatorname{sgn}_0(q)\), using the *ternary* sign for \(g\), and set
\[
D_iq(x)=x_i\bigl(q(x)-q(x^{\oplus i})\bigr)/2,\qquad
\sigma_i(x)=\operatorname{sgn}(D_iq(x)),
\]
using the formal statement’s *binary* sign for \(\sigma_i\). Let \(B\) count, in expectation, directed edges from an active vertex to a vertex of different ternary sign. On pairing the endpoints of an \(i\)-edge, their two directed counts sum to \(|g(x)-g(x^{\oplus i})|\): zero for equal signs, one for an exit to zero, two for opposite nonzero signs. This equals
\((g(x)-g(x^{\oplus i}))x_i\sigma_i(x)\), since \(g\) is monotone in \(q\); when the signs agree both sides vanish. The slope is the same at both endpoints. Summing gives
\[
B=\mathbb E\!\left[g(X)\sum_i X_i\sigma_i(X)\right].
\]
Let \(A=\{q\ne0\}\), \(W=\{\sigma(x):x\in A\}\), and \(Z(x)=\max_{w\in W}|\langle x,w\rangle|\). Consequently \(B/\rho\le\mathbb E[Z\mid A]\). Changing one bit changes \(Z\) by at most two. The cube Laplace bound gives \(\mathbb E e^{tZ}\le e^{t\mathbb EZ+nt^2/2}\); conditional Jensen gives \(\rho e^{t\mathbb E[Z\mid A]}\le\mathbb E e^{tZ}\). Taking logarithms and choosing \(t=(\mathbb E[Z\mid A]-\mathbb EZ)/n\) gives
\[
\mathbb E[Z\mid A]\le\mathbb EZ+\sqrt{2n\log(1/\rho)}.
\]

It remains to bound \(\mathbb EZ\) without a \(\sqrt{\log n}\) loss. Use normalized Hamming distance on \(W\). For \(r\ge1\), a \(\delta\)-separated subfamily of size \(M\) satisfies \(M\le(5e/\delta)^{2r}\) for \(0<\delta\le1\). Indeed, sample \(k=r+\lceil3\log M/\delta\rceil\) coordinates independently with replacement. The probability of any pair having identical traces is at most \(\binom M2 e^{-k\delta}<1\), so some trace has \(M\) distinct patterns. Its VC dimension is at most \(r\). The Sauer bound gives
\[
M\le\sum_{i=0}^r\binom ki\le(ek/r)^r.
\]
For the first inequality, deleting the last coordinate counts the projected family once and the traces admitting both extensions once more; these families have dimensions at most \(r\) and \(r-1\), respectively, giving the binomial recurrence. For the second, multiply the sum by \((r/k)^r\) and bound it by \((1+r/k)^k\le e^r\). Now \(L=\log(M)/r\) satisfies \(e^L\le e(2+3L/\delta)\le(5e/\delta)e^{L/2}\), proving the packing bound.

Take a singleton net \(T_0\), and for \(j\ge1\) a maximal \(4^{-j}\)-separated net \(T_j\). Give every member of \(T_j\) a parent within distance \(4^{-(j-1)}\) in \(T_{j-1}\). Once \(4^{-j}<1/n\), the net is all of \(W\). Each child-minus-parent vector has squared Euclidean norm at most \(4n\,4^{-(j-1)}\). For a finite family \(F\) of vectors of squared norm at most \(V\), the expected maximum Rademacher dot product is at most \(\sqrt{2V\log|F|}\): each exponential moment is at most \(e^{t^2V/2}\) by the product of coshes, and Jensen followed by summation and optimization gives the claim. Apply this to both signs of every increment. Since \(\log(2|T_j|)\le10rj\), telescoping down the parent chains gives
\[
\mathbb EZ
\le \sqrt n+\sqrt{80nr}\sum_{j\ge1}2^{-(j-1)}\sqrt j
\le \sqrt n+4\sqrt{80nr}.
\]
The root term follows from its second moment \(n\). If \(r=0\), \(W\) is a singleton and only that term is needed. Combining with conditioning gives the displayed bound with constant \(40\).

For degree at most \(d\), take a maximum-degree nonzero monomial with coordinate set \(S\). Under every fixing outside \(S\), its coefficient is unchanged, since it has no strict superset in the support. The average of the restricted polynomial times \(\prod_{i\in S}x_i\) is that nonzero coefficient, so at least one of the \(2^{|S|}\) assignments is active. Thus \(\rho\ge2^{-|S|}\ge2^{-d}\). In particular,
\[
\frac{B}{\rho d\sqrt n}
\le 40\sqrt{\frac r{d^2}+\frac{(d+1)\log 2}{d^2}}.
\]
A sequence with divergent left side must have \(r/d^2\to\infty\).

**Determinant calibration.** For \(M(x)=M_0+\sum_i x_i u_iv_i^\top\) of size \(s\), column multilinearity gives
\[
\det(M+tuv^\top)=\det M+t\,v^\top\operatorname{adj}(M)u.
\]
Terms replacing two or more columns vanish because the replacement columns are proportional; the single-column terms are exactly the cofactor expansion on the right. Taking \(t=-2x_i\) gives \(D_i\det M(x)=v_i^\top\operatorname{adj}(M(x))u_i\), **including at singular vertices**. Thus every orientation labels the fixed features \(w_i=(v_{ij}u_{ik})_{j,k}\) by one homogeneous linear functional on \(\mathbb R^{s^2}\), with zero labeled positive. A shattered feature set is linearly independent: given a nonzero relation with coefficients \(c_i\), realize the labels \(\{i:c_i\ge0\}\) and their complement by two functionals. Their difference has strictly the sign of \(c_i\) wherever \(c_i\ne0\), contradicting the relation. Hence \(r\le s^2\), giving \(B/\rho=O(s\sqrt n)\). This is a bound in the **pencil size**, not necessarily its actual degree.

**Why the test does not settle \(P\).** Let \(m\) be odd and take
\[
q(z,x,y)=\prod_{\ell=1}^{k}\frac{1+z_\ell}{2}\;\sum_{j=1}^m x_jy_j .
\]
It has actual degree \(d=k+2\) and \(\rho=2^{-k}\), since the odd sum never vanishes. On active inputs the derivative orientations on the \(2m\) nongate coordinates are exactly \((y,x)\). They realize every pattern, so \(r\ge2m\). Yet the flux identity gives the exact score
\[
\frac B\rho=k+2\mathbb E\left|\sum_jx_jy_j\right|\le k+2\sqrt m.
\]
Each gate contributes one conditionally on activity; the remaining dot product is twice the pair-product sum, and its sign is \(g\). The inequality follows from the second moment \(m\). This is itself a rank-one pencil example: the sum is the determinant of \(\begin{pmatrix}0&-x^\top\\y&I_m\end{pmatrix}\), and the gates can be appended as scalar diagonal blocks.

Thus even arbitrarily sparse candidates with \(2^d\rho=4\) can pass the necessary high-VC test without large sensitivity. At \(k=0\) the loss is explicit: the orientation supremum is \(2m\) at **every** input, while the actual flux is at most \(2\sqrt m\). The test excludes low-VC families, but taking the supremum discards the dependence between the realized orientation and the input that produced it.
