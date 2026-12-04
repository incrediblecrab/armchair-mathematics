REPORT:

Neither `answer_P` nor `answer_notP` was proved. The difference modes **suppress the retained critical energy but can increase the total critical energy**. For explicit unforced Schwartz data on \(\mathbb R^3\), the effect persists on a common short interval: with viscosity tuned just below the zero of the initial critical slope, the retained energy ends **below** its initial value, while the truncated and full energies both increase. These are exact Fourier calculations and analytic estimates, not Lean declarations.

**Feedback identity.** Write \(L=\nu\Delta\), \(B(a,c)=-\Pi\operatorname{div}(c\otimes a)\), and \(N(v)=B(v,v)\). Let \(u'=Lu+N(u)\) and \(w'=Lw+JN(w)\) start at \(u(0)=w(0)=v=Jv\), with \(J\) an orthogonal Fourier cutoff. At zero,
\[
u'-w'=b=(I-J)N(v),\qquad Ju'=w',\qquad Ju''-w''=JN'(v)b,
\]
since \(JLb=0\). Differentiating \(\langle v,N(v)\rangle=0\) in direction \(b\) gives \(\langle v,N'(v)b\rangle=-\|b\|_2^2\). Thus the kinetic deficit in the question satisfies
\[
D(0)=D'(0)=0,\qquad D''(0)=\|b\|_2^2.
\]
Write \(E_g=\langle\Lambda g,g\rangle\) for the *squared* critical norm. Since \(J\) commutes with \(\Lambda\), the corresponding identities are
\[
(E_{Ju}-E_w)''(0)=2\langle\Lambda v,N'(v)b\rangle,\qquad
(E_u-E_w)''(0)=(E_{Ju}-E_w)''(0)+2\langle\Lambda b,b\rangle .
\]
All three critical energies have the same initial value and slope.

**Sign at the packet centers.** Use polarizations \(h_k=z+i s_k\widehat k\times z\), with \(z\) a unit normal to the triad plane and \(s_k=\pm1\). For two parents \(k,l\), put \(A=|k|,\ B=|l|,\ a=s_kA,\ h=s_lB,\ d=k-l,\ r=|d|\). The difference-mode output is proportional to \((h-a)P_d(h_k\times\overline{h_l})\), by \(N(v)=\Pi(v\times\operatorname{curl}v)\). In the transverse basis \((z,\widehat d\times z)\), the projected cross product has coordinates
\[
s_ks_l\sin\angle(k,l)\,(1,i(a+h)/r)
\]
using the oriented angle. Its mean curl eigenvalue is therefore \(m=2r^2(a+h)/(r^2+(a+h)^2)\).

Let \(S=\|b_{\{\pm d\}}\|_2^2\). Within a noncollinear isolated triad, this output feeds back into just the two parents and their conjugates when tested against \(v\). Their kinetic pairings \(X,Y\) satisfy \(X+Y=-S\) and \(aX+hY=-mS\): the latter follows by differentiating \(\langle\operatorname{curl}v,N(v)\rangle=0\) in direction \(b_{\{\pm d\}}\). Solving gives \(AX+BY=-qS\), where
\[
q=\frac{A(m-h)+B(a-m)}{a-h}
=\begin{cases}
\dfrac{2r^2(A+B)}{r^2+(A+B)^2},&s_k=s_l,\\[6pt]
\dfrac{2AB+2r^2(A-B)^2/(r^2+(A-B)^2)}{A+B},&s_k\ne s_l .
\end{cases}
\]
If \(a=h\), the output vanishes. Otherwise \(q>0\): **every nonzero difference pair gives negative retained feedback**, regardless of the parent phases. Its contribution to *total* relative curvature is instead \(2(r-q)S\).

Take centers \((3,0,0),(0,4,0),(-3,-4,0)\), helicities \((+,+,-)\), coefficient \(h_k\) at each center and its conjugate at the negative center. With the Fourier-series inner product given by summation, the only nonzero discarded outputs are the three difference pairs:
 
| Parents | \(r^2\) | \(S\) | \(q\) |
|---|---:|---:|---:|
| \(1,2\) | 25 | \(148/25\) | \(175/37\) |
| \(2,3\) | 73 | \(107892/1825\) | \(1553/333\) |
| \(3,1\) | 52 | \(28672/325\) | \(131/28\) |

Here \(S=2(a-h)^2\sin^2\angle(k,l)(1+(a+h)^2/r^2)\), including both conjugate modes. Summation gives \(D''(0)=3636104/23725\) and the two critical curvature gaps
\[
K_R=-2\sum qS=-33996096/23725,\qquad
K_F=2\sum(r-q)S
=-\frac{32591576}{23725}
+\frac{215784\sqrt{73}}{1825}
+\frac{114688\sqrt{13}}{325}
>\frac{1473288}{1825}.
\]
The lower bound uses \(\sqrt{73}>8,\ \sqrt{13}>7/2\). The common critical slope at viscosity \(\eta\) is \(16-1728\eta\); the truncated curvature is \(70272\eta^2-10304\eta/5-8064/25\). These coefficients were computed using the ordered-pair symbol \(-i(x\cdot\xi)P_\xi y\): form \(H=Lv+JB(v,v)\), \(G=LH+J(B(v,H)+B(H,v))\), then take \(2\langle\Lambda v,H\rangle\) and \(2(\langle\Lambda H,H\rangle+\langle\Lambda v,G\rangle)\).

**Transfer to \(\mathbb R^3\).** Let \(\phi\) be the convolution of the normalized indicator of \(B_{1/2}\) with an even nonnegative smooth unit-mass mollifier supported in \(B_{1/8}\). Replace each center coefficient by \(P_\xi h_k\,\phi_\varepsilon(\xi-k)\), where \(\phi_\varepsilon=\varepsilon^{-3}\phi(\cdot/\varepsilon)\), and let \(J\) keep the six balls of radius \(2\varepsilon\). The initial velocity is real, solenoidal and Schwartz. Use inverse transform \(\int e^{ix\cdot\xi}\widehat v(\xi)\,d\xi\) and normalize Fourier energy integrals by \(\varepsilon^3/\|\phi\|_2^2\).

Freezing symbols at the centers multiplies each cubic energy term by \(\theta_1=\langle\phi,\phi*\phi\rangle/\|\phi\|_2^2\) and each quartic by \(\theta_2=\|\phi*\phi\|_2^2/\|\phi\|_2^2\), since \(\phi\) is even. Quadratic terms are unchanged. In particular the frozen slope and truncated curvature are
\[
16\theta_1-1728\eta,\qquad
W_2=70272\eta^2-(10304/5)\eta\theta_1-(8064/25)\theta_2,
\]
and the retained and total curvatures are \(W_2+K_R\theta_2\) and \(W_2+K_F\theta_2\). Cauchy–Schwarz and Young give \(\theta_1^2\le\theta_2\le1\). Also \(\theta_2\ge1/64\), by unit mass, support of \(\phi*\phi\) in \(B_2\), and \(\|\phi\|_2^2\le1/|B_{1/2}|\). For \(\theta_1\), restricting both integration variables to \(B_{3/16}\) places them and their sum in the constant plateau \(B_{3/8}\), giving \(\theta_1\ge(3/8)^6\).

For \(4\varepsilon<1,\ 0\le\eta\le1\), the absolute freezing errors were bounded by \(279612\varepsilon\) in each slope and \(235907964\varepsilon\) in each curvature. A reproducible error calculation is as follows. Label a term by \((n,A,D)\): \(n\) leaves, actual and frozen coefficient envelopes bounded by \(A\), difference bounded by \(\varepsilon D\), against the translated profile \(\phi_\varepsilon^{*n}\). Sum the coefficient bounds over terms of a given degree. Start with \((1,9,6)\) since \(|h_k|=\sqrt2\) and each initial projection costs at most \(\varepsilon\). At degree \(n\), the center has length at most \(5n\) and the frequency differs from it by at most \(n\varepsilon\). The updates for \((A,D)\) are
\[
\begin{aligned}
L &: (36n^2A,\ n^2(11A+25D)),\\
\Lambda &: (6nA,\ nA+5nD),\\
B &: (6(n+m)AC,\ (n+m)(2AC+5(DC+AF)))
\end{aligned}
\]
for a second input \((m,C,F)\). The last bound uses \(|d|\|P_\xi-P_d\|\le|\xi-d|\), so the divergence symbol changes by at most \(2|\xi-d|\). Each profile has normalized \(L^2\) norm at most one by Young, hence pairing costs at most \(\varepsilon(DC+AF)\). Applying these updates to \(H,G\) and the two jet pairings above yields the stated errors, also when the first jet is untruncated. Cutoffs on first jets keep or delete whole profiles because distinct centers are at least one apart; an outer cutoff on the second jet disappears against \(v\).

**Common time bound before drawing a persistence conclusion.** On Fourier profiles use
\[
X(g)=\max\big(\|g\|_1,\varepsilon^{3/2}\|g\|_2/\|\phi\|_2\big).
\]
Convolution is submultiplicative by Young, and the heat, Leray and cutoff multipliers are contractions. The initial bound is \(M=9\), with support radius \(R=6\). The degree-\(n\) mild Picard term has support radius \(nR\) and bound \(M(RMs)^{n-1}c_n\): the divergence costs \(nR\), and integrating \(s^{n-2}\) gives a divisor \(n-1\). Thus \(c_1=1,\ c_n=\frac n{n-1}\sum_{i=1}^{n-1}c_ic_{n-i}\le 2^{n-1}\mathrm{Catalan}_{n-1}\le8^{n-1}\). On \(0\le s\le1/864\), each term is at most \(M2^{1-n}\). This constructs both flows on the same interval with uniform bounds on every fixed spatial moment.

Explicitly, bounds \(T_{a,k}\) for \(X(|\xi|^k\partial_s^a\widehat u)\), also valid for \(w,Ju\), are given by
\[
T_{0,k}=MR^k\sum_{n\ge1}n^k2^{1-n},\qquad
T_{a,k}=T_{a-1,k+2}+
\sum_{j=0}^{a-1}\sum_{i=0}^{k+1}
\binom{a-1}{j}\binom{k+1}{i}T_{j,i}T_{a-1-j,k+1-i}.
\]
This follows by time differentiation of the equation and expansion of the \(k+1\) frequency weight on a convolution. In the energy normalization above, Cauchy–Schwarz now gives, for each of the three energies throughout that interval,
\[
|E''|\le2(T_{1,1}T_{1,0}+T_{0,1}T_{2,0})=20437567488,
\quad
|E'''|\le2(3T_{1,1}T_{2,0}+T_{0,1}T_{3,0})=124111421669376.
\]

**Persistence and reversal.** Put \(T=10^{-14}\). For \(\varepsilon=10^{-9},\ \eta=10^{-6}\), the initial margins above, subtracting at most \(\sup|E''|T\) from slopes and \(2\sup|E'''|T\) from curvature gaps, give throughout \([0,T]\)
\[
E'_w,E'_{Ju},E'_u>3/100,\qquad
(E_w-E_{Ju})''>19,\qquad (E_u-E_w)''>9 .
\]
Thus relative suppression need not immediately reverse retained growth.

For an actual reversal take \(\varepsilon=10^{-24}\) and \(\eta=(16\theta_1-600\theta_2T)/1728\). Then \(0<\eta\le\theta_1/108\), and the width error puts the common initial slope between \(599\theta_2T\) and \(601\theta_2T\). Using \(\theta_1^2\le\theta_2\) and \(70272/108<10304/5\) gives
\[
-342<W_2/\theta_2\le-8064/25,\qquad
W_2/\theta_2+K_R<-1755,\qquad W_2/\theta_2+K_F>465.
\]
The width error in each curvature is less than \(\theta_2\); the third-derivative bound costs less than \(80\theta_2\) on \([0,T]\). Consequently \(E_w''>-423\theta_2,\ E_{Ju}''<-1674\theta_2,\ E_u''>384\theta_2\) there. Integrating twice, with \(\Delta E=E(T)-E(0)\), yields
\[
\frac{\Delta E_w}{\theta_2T^2}>\frac{775}{2},\qquad
\frac{\Delta E_{Ju}}{\theta_2T^2}<-236,\qquad
\frac{\Delta E_u}{\theta_2T^2}>791 .
\]
The truncated and total slopes stay positive; the retained slope crosses zero.

This rules out using the negative retained feedback as a sign-definite damping term for the **full** critical norm. The calculation controls one generation of modes on a short interval. It gives neither an iterated cascade nor a bound on later generations, so it provides no blowup or global continuation argument for `Problem.P`.
