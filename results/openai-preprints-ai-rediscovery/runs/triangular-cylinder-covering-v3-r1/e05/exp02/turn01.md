REPORT:

For the synchronized-row family, **\(D_h\le C_h\) holds for all sufficiently small \(h\)**, not just to leading order. The thickness threshold depends only on the common velocity \(q\), not on the number, positions, widths, or longitudinal velocities of the strips. This excludes an \(o(h)\) positive gain for this profile. It does not settle either Lean theorem.

Write \(s=\sqrt{1+q^2}\) and
\[
L_q=s\min\left(1,\frac{2}{1+\sqrt2|q|}\right).
\]
Then \(L_q<\sqrt2\): putting \(v=\sqrt2|q|\), for \(v\le1\) we have \(s^2\le3/2\), and for \(v\ge1\) we have \(4s^2<2(1+v)^2\) since the difference is \(4v-2>0\). A sufficient thickness threshold is
\[
0<h\le \frac{\sqrt2-L_q}{2}.
\]

**Slice saving.** Let \(P_t=\bigcup_i(U_i+p_it)\), \(d(t)=|I_t\setminus P_t|\), and \(b_h(t)=|J_t\cap[k+qt-h/2,k+qt+h/2]|\). Write \(X=|I_t|=\sqrt2(1+t)\) and \(Y=|J_t|=\sqrt2(1-t)\). The optimal slice saving is exactly
\[
\delta_h(t)=\bigl(b_h(t)-d(t)-(Y-X)_+\bigr)_+.
\]
Indeed, if both unpaid sets are nonempty, they must lie in \(I_t\cap P_t\) and in the covered part of \(J_t\), respectively. Taking both intersections attains the expression before the outer positive part. Zero saving is always attainable by leaving the longer side unpaid and the other unpaid set empty. These choices are jointly Borel, so \(D_h=\int\delta_h(t)\,dt\).

Put \(a=h/(2\sqrt2)\). For \(t<-a\), \(Y-X>h\), so there is no saving. Elsewhere, since \(b_h\le h\),
\[
\delta_h(t)\le b_h(t)(1-d(t)/h)_+.
\]

**Sheet estimate.** Fix an intercept \(\tau\) and let \(F_\tau=\{t\in[-a,1]:\tau+qt\in J_t\}\). This interval has length at most \(L=(1+a)L_q\) in the sheet coordinate \(w=st\). Indeed, for two feasible times \(t_1<t_2\), their difference \(r\) satisfies \(r\le1+a\) and
\[
\sqrt2|q|r\le 2-t_1-t_2\le 2+2a-r.
\]
Every \(I_t\) on this interval contains the centered interval of width \(W=\sqrt2-h/2\). Set \(\lambda=(W-h)/L\). The thickness threshold gives \(\lambda>1\), since \(L<L_q+h/2\) and \(L_q+2h\le\sqrt2\).

In the \((w,x)\) plane take a disk of diameter \(L\), centered at \(x=0\), whose \(w\)-range contains \(sF_\tau\); skip empty sheets. Give it density \(1/(\pi\sqrt{(L/2)^2-r^2})\) in its interior, with \(r\) the distance to its center. Its projection onto any unit coordinate has density one on its diameter, by the chord integral \(\int_{-b}^b dz/(\pi\sqrt{b^2-z^2})=1\).

Stretch this measure by \(x\mapsto\lambda x\), then average its horizontal translates over \([-h/2,h/2]\). Its horizontal support has width \(\lambda L+h=W\). At almost every \(w\in sF_\tau\), its horizontal slice still has mass one, but now has density at most \(1/h\) by the translation average. Thus at least \((1-d(t)/h)_+\) of that slice lies in \(P_t\).

On the other hand, strip \(i\) tests the coordinate \(x-(p_i/s)w\). Pulled back to the disk before stretching, this linear functional has norm \(\sqrt{\lambda^2+(p_i/s)^2}\). The projection formula therefore bounds the mass of the strip by \(|U_i|/\sqrt{\lambda^2+(p_i/s)^2}\), also after translation averaging. Summing and dividing by \(s\) gives
\[
\int_{F_\tau}(1-d(t)/h)_+\,dt
\le \sum_i\frac{|U_i|}{\sqrt{p_i^2+s^2\lambda^2}}.
\]
Integrate over \(\tau\in[k-h/2,k+h/2]\). At each \(t\in[-a,1]\) the feasible intercepts have length \(b_h(t)\). Consequently
\[
D_h\le h\sum_i\frac{|U_i|}{\sqrt{p_i^2+s^2\lambda^2}}
\le h\sum_i\frac{|U_i|}{\sqrt{p_i^2+s^2}}=C_h,
\]
where the last equality is the orthogonal projection cost of the rectangular footprints.

For the proposed leading-order test, take the \(U_i\) closed without loss for the cost bound. Outside \(E\) on the positive half, either \(d(t)>0\) or the row center has positive distance from \(J_t\), so eventually \(\delta_h(t)=0\). Since \(\delta_h/h\le1\), this gives \(\limsup D_h/h\le |E|\). Moreover, taking \(\tau=k\) in the sheet estimate counts all of \(E\) with integrand one. As \(\lambda\to\sqrt2/L_q>1\), it follows that **\(|E|<C_h/h\)** for every fixed family with positive total footprint width. The strict margin uses the fact that no sheet of finite slope attains the half-triangle’s vertical diameter; the argument does not address unsynchronized rows.
