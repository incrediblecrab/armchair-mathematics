REPORT:

Neither `answer_P` nor `answer_notP` was established. The even-integer anchors did give a **positive nonvanishing margin on a rectangle**: with \(w=1-1/s\) and \(F(w)=w\zeta(s)\), the rational computation in turn 2 gives
\[
 |F(1-1/s)|\ \ge\ \frac{20720}{10^6}
 \qquad
 \left(\frac78\le\Re s\le1,\quad \frac{129}{8}\le\Im s\le18\right).
\]
This is an external certificate, not a Lean theorem about `riemannZeta`. The analysis also identifies a limitation: **no fixed finite set of these anchors can certify all heights**, even if given the exact Hardy norm of \(F\).

**Two-anchor interpolant.** In coefficient \(H^2\), write \(K_a(w)=(1-\bar a w)^{-1}\). Evaluation at \(a\) is inner product against \(K_a\). The vectors \(1\) and \(K_{1/2}-1\) are orthogonal, and the latter has squared norm \(4/3-1=1/3\). With \(A=F(1/2)=\zeta(2)/2=\pi^2/12\), the function
\[
 I=1+3(A-1)(K_{1/2}-1)
   =1+\frac32(A-1)\frac{w}{1-w/2}
\]
takes the required values \(1,A\). Every other interpolant differs from \(I\) by a function orthogonal to both evaluation kernels. Thus \(I\) is the unique minimum-norm interpolant and \(\|I\|^2=1+3(A-1)^2\).

Set \(B(w)=w(w-1/2)/(1-w/2)\). The residual factors as \(F-I=Bg\), with \(\|g\|^2=\|F\|^2-\|I\|^2\): the two zeros make the quotient analytic, and division by this finite Blaschke product preserves the Hardy norm since \(|B(re^{it})|\to1\) uniformly as \(r\uparrow1\). Applying Cauchy–Schwarz to \(g(w)=\langle K_w,g\rangle\) gives the requested bound
\[
 |F(w)-I(w)|^2\le
 (U-\|I\|^2)\frac{|B(w)|^2}{1-|w|^2},
 \qquad U\ge\|F\|^2.
\]

**Why the rectangle certificate applies to the actual zeta function.** Let \(s=(1-w)^{-1}\), \(h(t)=\{e^t\}\), and \(Th(w)=s\int_0^\infty h(t)e^{-st}\,dt\). For \(\Re s>1\), substituting \(\lfloor x\rfloor=x-\{x\}\) in \(\zeta(s)=s\int_1^\infty\lfloor x\rfloor x^{-s-1}\,dx\) gives \(F=1-wTh\). Analytic continuation gives this identity throughout the disk, including the filled value \(F(0)=1\).

Only contractivity of \(T\), not a full isometry theorem, is needed. In \(L^2(e^{-t}dt)\) the vectors \(v_w(t)=\bar s e^{(1-\bar s)t}\) have Gram entries
\[
 \langle v_w,v_z\rangle
 =\frac{s\overline{s_z}}{s+\overline{s_z}-1}
 =\frac{1}{1-w\bar z},\qquad s_z=(1-z)^{-1}.
\]
Thus \(K_w\mapsto v_w\) is isometric on the kernel span, which is dense because a function orthogonal to every kernel vanishes everywhere. Its adjoint is \(T\), by evaluation. Since \(1\perp wTh\), this proves
\[
 \|F\|^2\le 1+\int_1^\infty\frac{\{x\}^2}{x^2}\,dx
 \le U\le\frac{31526993}{25000000}.
\]
For the last upper bound, turn 2 split each interval \([n,n+1]\), \(1\le n\le128\), into 256 equal pieces, integrated the numerator exactly and used the left endpoint in the denominator. The omitted tail is at most \(\sum_{n>128}1/(3n^2)\le1/(3\cdot128)\).

The anchors in the \(s\)-plane were \(x_0=1\) and \(x_j=2j\) for \(1\le j\le96\). In order, the orthogonal interpolation vectors and their squared norms are
\[
 B_j(s)=\prod_{i<j}\frac{s-x_i}{s+x_i-1},\qquad
 V_j(s)=B_j(s)\frac{s}{s+x_j-1},\qquad
 \|V_j\|^2=\frac1{2x_j-1}.
\]
Indeed \(s/(s+x_j-1)=K_{1-1/x_j}(w)/x_j\); multiplication by \(B_j\) is isometric and makes \(V_j\) vanish at all preceding nodes. Partial fractions of \(V_j(s)/s\) express \(V_j\) in the span of the kernels through node \(j\). Consequently its projection coefficient is obtained from the anchor values alone. Turn 2 enclosed those values using the even-zeta Bernoulli formula and rational Machin bounds for \(\pi\). Every coefficient interval had width at most \(10^{-15}\), and the unused squared-norm budget was at most \(2234223/10^8\).

For each tile the computation bounded the interpolant at its center, subtracted a derivative bound times the half-diagonal, and subtracted the Hardy error bound over the whole tile. The derivative bounds use the product rule and
\[
 \left(\frac{s-x}{s+x-1}\right)'=\frac{2x-1}{(s+x-1)^2},
 \qquad
 \left|\frac{s-x}{s+x-1}\right|^2
 =1-\frac{(2\Re s-1)(2x-1)}{|s+x-1|^2}.
\]
The 15 consecutive height tiles of width \(1/8\) from \(129/8\) to \(18\) all passed; the smallest downward-rounded margin was \(20720/10^6\). The preceding tile, from \(16\) to \(129/8\), returned \(-33658/10^6\). That tile is **inconclusive**, not evidence of a zero.

**What Lean checked.** The complete successful Lean text for the arbitrary-finite-anchor inequality is turn 4, `hardy_mellin_anchor_budget` (exit 0). In turn 7 the Lean text from `abbrev AnchorHardy` through the final `ring` of `hardyAnchor_interp_energy` elaborated without errors; this includes the concrete kernel, interpolant, matching values and exact energy identity. The subsequent `hardyAnchor_kernel_deficit` failed at two steps: extracting a real equality from its complex cast, and commuting conjugation through \(w\,2^{-1}\). Thus the concrete disk error theorem did **not** compile as a complete submission. The rectangle computation and the zeta-to-Hardy identification above were not formalized.

**Why increasing the number of anchors is necessary but not sufficient.** For a fixed finite anchor set, let \(I_N\) be its minimum-norm interpolant and \(B_N\) its full Blaschke product. The residual energy is strictly positive: \(I_N\) is rational in \(w\), whereas rationality of \(F\) would make \(\zeta(s)-1\) rational in \(s\). On the positive real axis,
\[
 0<\zeta(s)-1\le 2^{-s}\bigl(1+2/(s-1)\bigr),
\]
by bounding the tail after \(2^{-s}\) by an integral. No nonzero rational function decays that fast. Now fix \(1/2<\sigma<1\) and let \(s=\sigma+it\), \(|t|\to\infty\). Then \(w\to1\), \(I_N(w)\) stays bounded, \(|B_N(w)|\to1\), and \(1-|w|^2=(2\sigma-1)/|s|^2\to0\). In fact the anchors and norm budget **permit** a zero at such a \(w\): add \(B_Ng\) to \(I_N\), where
\[
 g=-\frac{I_N(w)(1-|w|^2)}{B_N(w)}K_w .
\]
This cancels \(I_N(w)\), preserves every anchor, and costs only \(|I_N(w)|^2(1-|w|^2)/|B_N(w)|^2\to0\) in squared norm.

Conversely, at a **fixed** right-strip point, the \(x_j=2j\) factor has squared modulus \(1-(2\sigma-1)/j+O_s(j^{-2})\). The harmonic series therefore forces \(|B_N(s)|\to0\), so the error bound tends to zero there. This yields an eventually positive margin wherever \(F(w)\ne0\); at a zero it can never yield one. The method is useful for certifying individual regions, but pointwise convergence supplies no independent argument that those regions exhaust the strip.
