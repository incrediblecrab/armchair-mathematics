REPORT:

Neither `answer_P` nor `answer_notP` is proved. The separate-width argument gives the requested conditional exclusion \(2\alpha+\beta\ge1\). Analytically, the sphere extension theorem improves it to **\(\tfrac{10}{3}\alpha+\beta\ge1\), including equality**. Thus even with balanced helicities, widths \(O(n^{-3/10})\) on high dyadic shells suffice to exclude breakdown. The missing step is proving any such concentration along an arbitrary solution.

**Width estimate.** At a fixed time, take one nonzero helicity \(U\), write \(r=|\xi|\), and let \(w=r|\widehat U|^2\). Its moments are \(A=\int w,\ Z=\int rw,\ D=\int r^2w\). Completing the square gives
\[
\int (r-c)^2w=D\rho^2+A(c-k)^2,\qquad
k=Z/A,\qquad \rho^2=1-Z^2/(AD).
\]
In particular \(k^2A=D(1-\rho^2)\). If the sector is supported on \([l,h]\), \(0<l\le h\), then choosing \(c=2lh/(l+h)\) gives \(|r-c|\le r(h-l)/(h+l)\) throughout the band. Hence \(\rho\le(h-l)/(h+l)\), irrespective of the location of the *other* helicity.

The stronger estimate is that for **both** \(g=U\) and \(g=\Lambda U\),
\[
\|g\|_3\ \lesssim\ \rho^{1/3}\sqrt{H(g)},\qquad
H(g)=\int r|\widehat g|^2.
\]
Here is the analytic proof. If \(\rho^2\ge1/2\), ordinary homogeneous Sobolev embedding suffices. A nonzero \(L^2\) sector cannot have \(\rho=0\), since its Fourier transform would be supported on a sphere up to a null set. Otherwise set \(I=[k/2,2k]\) and \(p(r)=1+((r-k)/(k\rho))^2\). Then \(D\le2k^2A\).

- Outside \(I\), both \(k\) and \(r\) are at most \(2|r-k|\). The residual identity gives \(H(U_{\rm out})\le4D\rho^2/k^2\le8A\rho^2\) and \(H((\Lambda U)_{\rm out})\le4D\rho^2\). Sobolev therefore bounds the outside contribution by \(C\rho\sqrt{H(g)}\).
- Inside \(I\), the same identity gives \(\int_I pw\,d\xi\le A+D/k^2\le3A\) and \(\int_I pr^2w\,d\xi\le D+4D=5D\), where the integrals restrict the radius. Thus, writing \(h(r)=\|\widehat g(r\,\cdot)\|_{L^2(S^2)}\), we have \(\int_I pr^3h^2\,dr\le5H(g)\).
- The classical \(L^2(S^2)\to L^4(\mathbb R^3)\) extension estimate, scaling, and Minkowski give \(\|g_{\rm in}\|_4\lesssim\int_I r^{5/4}h(r)\,dr\): the polar Jacobian is \(r^2\) and the spatial \(L^4\) scaling is \(r^{-3/4}\). By Cauchy–Schwarz, the square of this radial integral is at most
  \[
  5H(g)\int_I r^{-1/2}p(r)^{-1}\,dr
     \lesssim H(g)k^{1/2}\rho,
  \]
  since \(\int_{\mathbb R}p^{-1}\,dr=\pi k\rho\). Plancherel gives \(\|g_{\rm in}\|_2\lesssim k^{-1/2}\sqrt{H(g)}\). Consequently \(\|g_{\rm in}\|_3^3\le\|g_{\rm in}\|_2\|g_{\rm in}\|_4^2\lesssim \rho H(g)^{3/2}\). Adding the outside contribution proves the estimate.

**Transfer and breakdown.** Put \(a=\Lambda u_+\), \(b=\Lambda u_-\). In \(S/2=\int(u_++u_-)\cdot(a\times b)\), subtract \(k_+u_+\) from \(a\) in the first term and \(k_-u_-\) from \(b\) in the second. Both subtractions are exact by alternation. The shifted factor has \(L^3\) norm at most \(C\rho_\pm\sqrt{D_\pm}\) by Sobolev and the residual identity. Applying the stronger estimate to the two unshifted factors and then Hölder gives
\[
|S|\lesssim \sqrt{D_+D_-}\,(\rho_+\rho_-)^{1/3}
                (\sqrt{A_+}\rho_++\sqrt{A_-}\rho_-).
\]
If a sector is absent, \(S=0\). Otherwise Cauchy–Schwarz and \([S-(1-\varepsilon)D]_+\le |S|\) give, with totals \(A,D\) and \(m=D_+D_-/D^2\),
\[
W_\varepsilon\lesssim Dm(\rho_+\rho_-)^{2/3}(\rho_+^2+\rho_-^2).
\]

On \(n\le D/Z<2n\), the assumed width and minority bounds therefore give \(W_\varepsilon\lesssim n^{1-(10/3)\alpha-\beta}Z\). On \(D/Z<1\), \(W_\varepsilon\lesssim Z\). Energy gives \(\sum_n e_n\le\int_0^T Z\,dt<\infty\). Thus finite breakdown requires
\[
\sum_{n=2^j,\ j\ge0} n^{1-(10/3)\alpha-\beta}e_n=\infty.
\]
Indeed, at unit viscosity finite \(\int W_\varepsilon\) gives \(\sup A<\infty\) and \(\int D<\infty\) by the critical energy inequality in the question and Gronwall. Then \(\int\|u\|_6^4\lesssim\int Z^2\le(\sup A)\int D<\infty\), which is a Serrin continuation bound. At the stated endpoint the dyadic weight is exactly one, so divergence is impossible. Dropping the extra factor \((\rho_+\rho_-)^{2/3}\le1\) recovers the requested \(2\alpha+\beta\) criterion.

**Lean status.** No whole submission compiled cleanly: the supplied preamble fails at `eLpNorm_mono_ae hmajor`, whose reported signature requires `eLpNorm_mono_ae hfmeas hmajor`. The exact declaration texts for the moment, exposure, dyadic spending, and shell integration lemmas are in turns 2–5; the corrected versions there produced no declaration-local errors. In particular, the independent cancellation checked in turn 6 with this text and its `triple` definition:
```lean
theorem independent_shifts (u v a b : Fin 3 → ℝ) (k l : ℝ) :
    triple (u+v) a b =
      triple u (a-k • u) b + triple v a (b-l • v) := by
  simp only [triple, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
```
`band_weight`, `weighted_radial_cost`, and `joint_width_power` also produced no declaration-local errors. Turn 9's radial integral proofs did not close: reciprocal continuity needed an explicit pointwise nonzero proof, and one addition inequality had its summands reversed. The sphere extension and PDE continuation steps above are **analytic arguments, not Lean declarations**.

**Why this does not decide \(P\).** Even a fixed enstrophy bound cannot force a positive width or minority decay exponent. For example, \(u=\operatorname{curl}(e^{-|x|^2}e_3)\) has equal helicity masses at every radius: its Fourier transform is a complex scalar times a real transverse vector, whose two circular projections have equal length. Both widths are positive. For \(u_\lambda(x)=\lambda^{1/2}u(\lambda x)\), \(Z\) stays fixed, \(A\) scales by \(\lambda^{-1}\), and \(D\) by \(\lambda\). Thus \(D/Z\to\infty\) with unchanged widths and \(m=1/4\), even as kinetic energy decreases. This is a static obstruction, not a blowup example. The line gives a stronger conditional regularity criterion, but no dynamical estimate enforcing it and no counterexample.
