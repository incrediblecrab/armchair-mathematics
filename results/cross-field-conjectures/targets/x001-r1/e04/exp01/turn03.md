REPORT:

**No counterexample: the prescribed Alice vectors satisfy Eq. (20) for every odd \(L\ge5\), every \(0<t\le1\), and every choice of Bob’s unit vectors.** For the Bob vectors in the hypothesis, the inequality is strict. This rules out the entire \(t\asymp 1/L\) regime for this profile, not just the sampled tilts.

The classical bound is exactly \(\beta_C=2N=4L+2\). Indeed, \(N\) is odd, so every Alice sign vector satisfies \(\lvert\sum_i s_i\rvert\ge1\ge\lvert a\cdot s\rvert\). Its optimized score is therefore \(2(\operatorname{cut}(s)+\lvert\sum_i s_i\rvert)\). Each cut edge meets a minority-sign vertex, of degree two, so \(\operatorname{cut}(s)\le N-\lvert\sum_i s_i\rvert\). All-plus attains the bound.

**Exact certificate.** Write \(u(x)=(4-t^2x^2,4tx)/(4+t^2x^2)\), let \(y=u(1)_2\), and set \(T=\sum_i a_i u_i=(0,y)\). On the odd cycle choose the largest odd \(k<L/2\). The phase numerators \(1+(L-1)i\bmod 2L\) cover all odd residues, so there are vertices \(r,s\) with slopes \(+x,-x\), where \(x=\cot(\pi k/(2L))\). Since \(L/6<k<L/2\), we have \(1<x<2+\sqrt3<4\). Thus \(Y=u(x)_2\) satisfies
\[
\frac{Y}{y}-1=\frac{(x-1)(4-t^2x)}{4+t^2x^2}>0.
\]

For each edge \(e=ij\), put \(p_e=u_i+u_j\) and orient \(q_e=u_i-u_j\) as in \(M\). On the even-length path from \(r\) to \(s\) in the odd cycle, assign \(d_e\) alternately \(+y/Y,-y/Y\), starting at \(r\); put \(d_e=0\) elsewhere. The sum telescopes:
\[
\sum_e d_ep_e=(y/Y)(u_r-u_s)=2T,\qquad |d_e|\le1.
\]
Also \(\sum_e p_e=2\sum_i u_i\). Hence, for hub vectors \(v_+,v_-\), the **original Frobenius matrix** is exactly
\[
H=\sum_e(q_ev_e^T+p_ew_e^T),\qquad
w_e=\tfrac{1+d_e}{2}v_++\tfrac{1-d_e}{2}v_-.
\]
Each \(w_e\) has norm at most one. Since \(p_e\perp q_e\), each summand has squared Frobenius norm at most \(\|q_e\|^2+\|p_e\|^2=4\). Summing over the \(N\) edges gives \(\|H\|_F\le2N=\beta_C\). For the prescribed Bob vectors, the hubs have opposite nonzero second components. On every even-cycle edge \(w_e=(v_++v_-)/2\) therefore has norm strictly below one, and \(p_e\ne0\), making the bound strict.

Exact interval arithmetic independently gave \(\Delta<0\) at all **148** tested \(t=c/L\) points. At \(L=511\), \(1000\Delta/t^2\) lay in \([-1901888,-1901887]\) for \(t=1/L\), versus \([-19759,-19758]\) for \(t=L^{-6}\): the larger tilt moved farther below equality even after scaling out \(t^2\). The certificate excludes this slope profile; it does not decide Eq. (20) for unrestricted Alice vectors.
