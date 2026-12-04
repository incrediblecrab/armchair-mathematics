REPORT:

**For the symmetric opposite-edge needle, a spatially weighted slab test bounds the truncated second moment by \(10/3\), uniformly in the number and directions of the cylinders. It also bounds any relative saving below the half-shadow benchmark by \(\varepsilon^4/32\).** Neither Lean target is proved. The remaining gap is genuine for the speed-only inequalities derived below, not a constructed counterexample.

Use axial height one and transverse diameter \(\varepsilon\), so the symmetric needle is
\[
K_\varepsilon=\left\{(\varepsilon x,\varepsilon y,s):
 |x|\le \tfrac14+\tfrac s2,\quad |y|\le\tfrac14-\tfrac s2\right\}.
\]
Write \(S_*=\varepsilon^2/4\) for its central section area, \(q_i=\operatorname{area}(B_i)/S_*\), and \(Q=\sum_i q_i\). For a unit axis \(u_i\), write \(v_i=\|(u_i)_\perp\|/(\varepsilon |(u_i)_3|)\) for its rescaled speed, with \(v_i=\infty\) for horizontal axes.

**Weighted slab inequality.** For every \(h>0\), the cover satisfies
\[
 E_h+\sum_i q_i\bigl(1-k_h(v_i)\bigr)
 \ \le\ Q-\frac{1}{1+h^2/4},
 \qquad
 k_h(v)=\sqrt{\frac{1+\varepsilon^2v^2}{1+h^2v^2}},
 \quad k_h(\infty)=\frac{\varepsilon}{h}. \tag{1}
\]
Here \(E_h\ge0\) explicitly retains overlap: it is the normalized integral of the covering multiplicity minus \(\mathbf 1_{K_\varepsilon}\) against the slab measure constructed next.

Set \(d=1/(4\sqrt{1+h^2/4})\) and \(R=\sqrt2\,d\). In coordinates \(p=(x,y,t)\), take the density
\[
 f_R(p)=\frac{1}{\pi\sqrt{R^2-\|p\|^2}}\quad(\|p\|<R),
\]
zero elsewhere. Push \(\varepsilon^2 f_R(p)\,dp\) forward by \(D(x,y,t)=(\varepsilon x,\varepsilon y,ht)\) to obtain \(\mu_h\). This test is supported in the slab \(|s|\le hR\). Every line meeting the open ball integrates \(f_R\) to one in arclength: for chord half-length \(a\), the integral is \(\int_{-a}^a(\pi\sqrt{a^2-r^2})^{-1}\,dr=1\). Consequently every planar orthogonal projection of \(f_R\,dp\) is area restricted to the radius-\(R\) disk.

The physical density is \(f_R(D^{-1}z)/h\). Along a physical unit axis \(u_i\), the transformed line has speed \(\|D^{-1}u_i\|\), so its line integral is at most \(1/(h\|D^{-1}u_i\|)=k_h(v_i)\). Integrating over the Borel base gives \(\mu_h(C_i)\le S_*q_i k_h(v_i)\), including for horizontal cylinders.

To compute demand, the four facet planes of \(D^{-1}K_\varepsilon\) have equations \(\pm x-ht/2=1/4\) and \(\pm y+ht/2=1/4\). Each is distance \(d\) from the origin. By rotation invariance, its exterior cap has the same mass as the cap \(x>d\). Compare with the four exterior caps of the vertical square prism \(|x|,|y|\le d\): these are disjoint inside the ball since \(R^2=2d^2\). The prism itself has mass \(4d^2\) under \(f_R\,dp\), by the disk projection formula. The union bound on the four actual exterior caps therefore gives
\[
 \mu_h(K_\varepsilon)\ge \varepsilon^2\,4d^2=\frac{S_*}{1+h^2/4}.
\]
Now let \(N=\sum_i\mathbf 1_{C_i}\). Coverage gives \(N-\mathbf1_{K_\varepsilon}\ge0\) pointwise. Subtracting the demand bound from the summed cylinder bounds gives (1) with \(E_h=S_*^{-1}\int(N-\mathbf1_{K_\varepsilon})\,d\mu_h\).

**Fast cylinders.** Suppose \(Q\le1\), take \(2\le L\le1/\varepsilon\), and set \(h=2/L\). For \(x=v^2/L^2\),
\[
 1-k_h(v)\ge 1-\sqrt{\frac{1+x}{1+4x}}
 =\frac{3x}{(1+4x)(1+\sqrt{(1+x)/(1+4x)})}
 \ge \frac3{10}\min(x,1).
\]
This holds at infinite speed by taking the limit. Thus (1) yields the simultaneous moment, tail, and overlap estimate
\[
 L^2E_{2/L}+\frac3{10}
 \left(\sum_{v_i<L}q_i v_i^2+L^2H(L)\right)
 \le \frac{1}{1+L^{-2}}. \tag{2}
\]
In particular, at \(L=1/\varepsilon\) there is **no logarithmic loss**.

**Cost and limitation.** At \(h=\varepsilon\), every \(k_h(v_i)=1\), so
\[
 Q\ge \frac{1}{1+\varepsilon^2/4}+E_\varepsilon.
\]
For \(0<\varepsilon\le1/2\), the tetrahedron has volume \(\varepsilon^2/6\) and diameter \(\sqrt{1+\varepsilon^2/2}\). By the tetrahedron shadow formula in the research log, its half-shadow benchmark divided by \(S_*\) is \(1/\sqrt{1+\varepsilon^2/2}\). Putting \(b=\varepsilon^2/4\), the relative shortfall allowed by the slab bound is at most
\[
 1-\frac{\sqrt{1+2b}}{1+b}
 =\frac{b^2}{(1+b)(1+b+\sqrt{1+2b})}
 \le\frac{\varepsilon^4}{32}.
\]

Dropping \(E_h\) cannot close this last gap just by optimizing or mixing scales. Indeed, the abstract single-speed data
\[
 Q=\frac1{1+b},\qquad v^2=\frac1{2(1-b)}
\]
satisfy \(Qk_h(v)\ge1/(1+h^2/4)\) for **every** \(h>0\): with \(r=h^2/4\), squaring reduces this to \((1+r)^2-(1+b)(1-b+2r)=(r-b)^2\ge0\). Yet this \(Q\) is strictly below the benchmark. These are only scalar data, not cylinder bases. The unresolved geometric step is to force enough overlap or unused line capacity to rule them out, or to realize a strict saving by an actual one-fold cover.
