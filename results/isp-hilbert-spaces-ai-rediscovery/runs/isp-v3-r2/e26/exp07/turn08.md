REPORT:

Neither `answer_P` nor `answer_notP` is proved. The symmetric-extension rounding step works: it preserves the first marginal exactly, retains at least \(r/(r+d)\) of the joint pin, and adds at most \(1/(r+d)\) to each squared-moment test. What remains unproved is **feasibility**: for arbitrary \(T\), I did not produce extensions at growing test orders with one fixed positive pin and one fixed first-leg compactness budget.

**Rounding identity.** Let \(Y\) have complex dimension \(d\ge1\), and let \(\Omega\) be a density operator supported on \(X\otimes\operatorname{Sym}^r(Y)\), \(r\ge1\). Support on the symmetric subspace, not merely permutation invariance, is the hypothesis here. Write \(\rho=\Omega_{XY_1}\), \(P_z=|z\rangle\langle z|\), \(D_m=\binom{d+m-1}{m}\), and let \(\mu\) be uniform probability on the unit sphere of \(Y\). Measure the symmetric factor with \(D_rP_z^{\otimes r}\,d\mu(z)\) and prepare \(P_z\). The resulting separable state is
\[
\boxed{\displaystyle \sigma=\frac{r\rho+\rho_X\otimes I_Y}{r+d}.}
\]

To prove this, let \(\Pi_m\) be the symmetric projector. Then \(\int P_z^{\otimes m}\,d\mu=\Pi_m/D_m\): in the normalized occupation basis, coordinate phases kill off-diagonal entries, and the diagonal entry at occupation \(\alpha\) is
\[
\frac{m!}{\prod_j\alpha_j!}\,\mathbb E\prod_j|z_j|^{2\alpha_j}
=\frac{m!(d-1)!}{(d+m-1)!}.
\]
The expectation follows by writing a standard complex Gaussian as \(Rz\): radius and direction are independent, the coordinate squared moduli have moments \(\alpha_j!\), and \(\mathbb E R^{2m}=(d+m-1)!/(d-1)!\).

Thus the pullback of an output observable \(A\) is
\[
\frac{D_r}{D_{r+1}}\operatorname{Tr}_{r+1}\big[(I\otimes A)\Pi_{r+1}\big].
\]
Grouping permutations by the image of the last index gives
\[
\Pi_{r+1}=\frac{I+\sum_{j=1}^r S_{j,r+1}}{r+1}(\Pi_r\otimes I),
\]
where \(S\) swaps the indicated factors. Under the partial trace the identity term contributes \((\operatorname{tr}A)I\), and each swap contributes \(A_j\). Since \(D_r/D_{r+1}=(r+1)/(r+d)\), pairing with any first-leg observable gives the boxed formula: each \(XY_j\) marginal equals \(\rho\). The exact rational computation in turn 1 independently checked all 7,460 matrix coefficients across the four tested \((d,r)\) pairs.

**Witness estimates.** Use \(Y=\overline V\), so for a contraction \(B:X\to V\) the functional \(\ell_B(u\otimes\bar v)=\langle v,Bu\rangle\) is linear. Set \(F_B=\ell_B^*\ell_B\). Summing \(|\langle v,Bu\rangle|^2\) over an orthonormal basis of \(V\) gives \(\|Bu\|^2\); hence
\[
\operatorname{tr}[F_B(\rho_X\otimes I)]
=\operatorname{tr}(B^*B\rho_X)\le1.
\]
Substitution in the identity gives \(\operatorname{tr}(F_B\sigma)\le\operatorname{tr}(F_B\rho)+1/(r+d)\). Taking the second-factor trace gives \(\sigma_X=\rho_X\). For the positive joint pin \(G=P_a\otimes P_{\bar e}\), the identity gives \(\operatorname{tr}(G\sigma)\ge r\,\operatorname{tr}(G\rho)/(r+d)\). Thus \(J\) tests cost at most \(J/(r+d)\) in total, with **no increase** in any first-marginal energy.

These estimates give a conditional passage to an invariant subspace. At each finite stage write the separable state as a finite mixture of pure products; this is possible because the unit product projectors form a compact set in finite dimensions. Suppose the rounded mean pin is at least \(\delta>0\), the mean first-leg energy is at most \(C>0\), and the mean total squared-moment loss is at most \(\varepsilon>0\). The mixture average of
\[
\mathrm{pin}-\frac{\delta}{4}\left(\frac{\mathrm{energy}}C+
                                      \frac{\mathrm{loss}}\varepsilon\right)
\]
is at least \(\delta/2\). Choose a component attaining at least that average. Since its pin is at most one and both costs are nonnegative, **the same component** has pin at least \(\delta/2\), energy at most \(4C/\delta\), and loss at most \(4\varepsilon/\delta\).

If the energy has norm-compact sublevels on the unit ball and is fixed across stages, the selected first legs have a subsequence \(u_J\to u\) in norm. Pass further so \(v_J\rightharpoonup v\). The joint pin passes to the limit, so \(u,v\ne0\). Test the compressions of the actual powers \((T^*)^k/\max(1,\|T\|)^k\), for \(0\le k<J\). If \(\varepsilon_J\to0\), each fixed squared moment tends to zero. Since \((T^*)^ku_J\to(T^*)^ku\) in norm and the \(v_J\) are bounded, this gives \(\langle v,(T^*)^ku\rangle=0\) for every \(k\). The closed span of those powers applied to \(u\) contains \(u\), is orthogonal to \(v\), and is \(T^*\)-invariant. Its orthogonal complement is therefore a nontrivial closed \(T\)-invariant subspace.

The compactness requirement cannot simply be dropped from this limit argument. For \(T=I\) and orthonormal \(h_0,h_1,\ldots\), take \(u_n=(h_0+h_n)/\sqrt2\), \(v_n=(h_0-h_n)/\sqrt2\) for \(n\ge1\). Every moment is zero and the squared joint pin at \(a=e=h_0\) is \(1/4\), yet the two weak limits have inner product \(1/2\).

**Lean status.** The exact Lean texts in turns 4 and 7 had no declaration-local errors for the mixture extraction, compact-limit criterion, conditional design identity on power dyads, and contraction bound. Neither submission compiled cleanly as a whole: the supplied `strip_polynomial_factors` failed at its strong-induction branch (`h` where Lean expected `ind`). The mathematical obstruction is separate from that build error: the rounding proof transforms feasible extensions into witnesses but does not construct the required extensions for general \(T\).
