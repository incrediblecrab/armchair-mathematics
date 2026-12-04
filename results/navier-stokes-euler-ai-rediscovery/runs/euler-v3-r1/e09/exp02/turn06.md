REPORT: Neither `answer_P` nor `answer_notP` is proved. The Fourier-packet test does give a signed gain: for one admissible Schwartz velocity, the full \(\partial_2u_3(0,t)\) increases, and the packets at \(\pm Nk_2\) contribute positively for \(N=2,4,6,8\), simultaneously for \(0<t\le 2^{-100}\). In the atomic model I get a positive leading Taylor coefficient at **every even \(N\ge2\)**. These are transfers from the launch modes, not evidence that one generated octave drives the next.

**Exact convolution.** Take the sine amplitudes
\[
 A_1=(0,1,1),\qquad A_2=(-1,0,0),\qquad A_3=(1,0,0).
\]
Use the inverse Fourier convention \(u(x)=\int e^{i\xi\cdot x}\,d\widehat u(\xi)\), and write \(\partial_t^n\widehat u|_0=-iD_n\). The atomic initial values are \(D_0(\pm k_j)=\pm A_j/2\). With \(P_q\) the orthogonal projection onto \(q^\perp\), the exact recursion used was
\[
 D_{n+1}(q)=-P_q\sum_{j=0}^n {n\choose j}
       \sum_{\ell+m=q}(q\cdot D_j(\ell))D_{n-j}(m),\qquad D_{n+1}(0)=0 .
\]
This follows by differentiating projected Euler in divergence form; no modes are discarded. Summing \(q_2D_n(q)_3\) gives:

| \(n\) | Nonzero modes | Full \(\partial_t^n\partial_2u_3(0,0)\) | Part at \(\pm2k_2\) |
|---:|---:|---:|---:|
| 0 | 6 | 0 | 0 |
| 1 | 8 | 2 | 0 |
| 2 | 30 | 0 | 0 |
| 3 | 64 | \(-35046902/1676285\) | \(736/85\) |

In particular the positive doubled-packet term is **not** a positive full cubic term. Exact recursion at the higher target frequencies gives the following coefficients \(c_N\) of \(t^{N+1}\) in the filtered gradient:

| \(N\) | \(c_N\) |
|---:|---:|
| 2 | \(368/255\) |
| 4 | \(25408/235875\) |
| 6 | \(15272848/8060241875\) |
| 8 | \(475525565696/33054640857039375\) |

**Why the leading sign persists.** An order-\(n\) term uses \(n+1\) initial frequencies. To reach \(Nk_2\) with at most \(N+2\) leaves requires either only \(k_2\)-axis leaves, or \(N\) positive \(k_2\) leaves and one opposite pair from another axis. The single-axis field is a stationary shear. The \(k_2,k_3\) subsystem is also a stationary shear, \((-\sin 2y+\sin 3z,0,0)\). Thus only the \(k_1,k_2\) subsystem contributes, first at order \(N+1\).

Write \(X=y,\ Y=x,\ k=2\). The horizontal base shear is \(-\sin(kX)\) in the \(Y\) direction. The partner supplies \(\sin Y\) in the \(X\) direction and \(\sin Y\) in the passive vertical component \(w\). Exactly one partner leaf must supply \(w\), since the equation for \(w\) is linear in its initial value and the horizontal equations are independent of \(w\). Only the positive-frequency part \(U=-e^{ikX}/(2i)\) of the shear is needed for the positive target.

For partner sign \(\sigma=\pm1\), passive transport by \(U\) gives the coefficient at \((mk,\sigma)\)
\[
 \frac{\sigma}{2i}\frac{(\sigma t/2)^m}{m!}.
\]
The horizontal perturbation \(h_X\), linear in the other partner leaf, has this same coefficient multiplied by \(b_m\), where
\[
 b_0=1,\qquad
 b_{m+1}=b_m\frac{m^2+\rho^2-1}{(m+1)^2+\rho^2},\qquad \rho^2=1/4.
\]
Indeed, its linearized vorticity satisfies
\(\zeta_t=-U\partial_Y\zeta+k^2Uh_X\), and at \((mk,\sigma)\) incompressibility gives \(h_X=i\sigma\zeta/((mk)^2+1)\). Substituting once gives precisely the displayed multiplier from \(m\) to \(m+1\).

Now \(\partial_t\bar w=-\partial_X\overline{u_Xw}\), with the bar denoting the \(Y\)-average. The base \(u_X\) is zero, so the required product is the linearized \(h_X\) times the base-transported \(w\). Pairing opposite partner signs, summing over the split \(m+(N-m)\), differentiating in \(X\), adding the conjugate target and integrating in time gives, for even \(N\),
\[
 c_N=\frac{(2N)^2}{2^N(N+1)!}S_N,\qquad
 S_N=\sum_{m=0}^N(-1)^m{N\choose m}b_m .
\]
There is a direct sign proof, without extrapolating the table. Put \(B(z)=\sum b_mz^m,\ \theta=z\partial_z\). The recurrence gives
\((1-z)(\theta^2+\rho^2)B+zB=\rho^2\). The binomial transform is \(S(z)=(1-z)^{-1}B(-z/(1-z))\), so
\[
 \bigl(L^2+\rho^2-z\bigr)S=\rho^2,\qquad L=(1-z)\theta-z .
\]
Using \(Lz^n=nz^n-(n+1)z^{n+1}\) and writing \(\Delta_n=S_n-S_{n-1}\) gives
\[
 \Delta_1=\frac{1-\rho^2}{1+\rho^2},\qquad
 (n^2+\rho^2)\Delta_n
 =n(n-1)\Delta_{n-1}+(1-\rho^2)S_{n-1}\quad(n\ge2).
\]
Since \(S_0=1\) and \(\rho^2=1/4\), induction gives \(0<\Delta_n\le1\): for the upper bound use \(\Delta_{n-1}\le1,\ S_{n-1}\le n\). Thus \(1<S_N\le N+1\). This proves the sign, but also bounds the direct coefficient by \((2N)^2/(2^N N!)\).

**Finite-width and time errors.** Replace each signed atom by a translated radial smooth bump of mass one and radius \(\epsilon=2^{-100}\), retaining its vector weight, then apply \(P_\xi\). The resulting velocity is real and odd. Its Fourier density is smooth and compactly supported away from zero, so the velocity is Schwartz; transversality gives zero divergence. These facts give all three `AdmissibleInit` conditions analytically.

The initial Fourier variation is at most \(M=4\) and the support radius at most \(K=4\). Write \(a_n=D_n/n!\) for Taylor coefficients. A binary convolution tree with \(s\) leaves at a node has normalized multiplier \((q\cdot v)P_qw/(s-1)\), up to sign, bounded in bilinear norm by \(sK/(s-1)\le2K\). There are at most \(4^n\) ordered binary trees at order \(n\); hence \(\|a_n\|_{\rm TV}\le MR^n,\ R=8KM=128\), with support radius \((n+1)K\). This series gives a classical local solution for \(R|t|<1\): spatial and time differentiation cost only polynomial factors in \(n\) on smaller intervals, and absolute convergence permits substitution into Euler. For fixed width the same tree bound holds in \(L^2\) with the prefactor \(M\) replaced by the initial Fourier \(L^2\) norm, by keeping one leaf in \(L^2\) and using Young’s inequality at each node.

Use smooth reflection-symmetric filters equal to one within distance \(1/4\) of the chosen pair and zero beyond \(1/3\), valued in \([0,1]\). Through order \(p=N+1\) in the table, \((p+1)\epsilon<1/4\), so each tree sees the same filter value as at its atomic center. Below order \(p\), the only possible hit uses \(N\) same-sign \(k_2\) leaves. Its filtered vertical gradient vanishes even at finite width: the isolated \(k_2\) packet is equivariant under \(z\mapsto-z\), as are the Euler multiplier and the filter, whereas \(\partial_2u_3(0)\) changes sign.

The absolute width error in the coefficient at order \(p\) is at most
\[
 W_p=M(p+1)\bigl(1+2K(p+1)\bigr)R^p\epsilon .
\]
Indeed, \(q\mapsto(q\cdot v)P_qw\) is \(2\)-Lipschitz for unit inputs: off zero use \(\|dP_q[h]\|=|P_qh|/|q|\), and at zero use continuity of the combined multiplier. Thus each normalized internal multiplier changes by at most \(2s\epsilon/(s-1)\le4\epsilon\). Each projected leaf changes by at most \(\epsilon/(1-\epsilon)\le3\epsilon/2\) times its original magnitude. Telescoping the \(p\) internal factors relative to their bound \(2K\) and the \(p+1\) leaves costs at most \(2(p+1)\epsilon\) times the tree bound. The root gradient multiplier is at most \((p+1)K\) and itself changes by at most \((p+1)\epsilon\), giving \(W_p\).

For \(0<t\le\tau=2^{-100}\), the tail after division by \(t^p\) is at most
\[
 H_p=KM R^{p+1}\tau\,
       \frac{(p+2)-(p+1)R\tau}{(1-R\tau)^2},
\]
by summing \(\sum_{j>p}KM(j+1)R^j t^{j-p}\). Exact rational comparison gives \(W_p+H_p<c_N/64\) in all four rows. The same comparison holds with \(p=1,c=2\) for the full gradient **increment** from time zero. Thus each claimed positive-time gain is at least \(63/64\) of its stated leading term.

**Where the cascade fails to close.** For these polarizations the only nonzero doubled sine amplitudes in the third derivative are \((0,0,184/85)\) at \(2k_2\) and \((0,1431/370,0)\) at \(2k_3\). Feeding just those amplitudes back into the cubic-order recursion gives zero at all three next doubled carriers. The positive \(4k_2\) term computed above instead uses four launch \(k_2\) leaves and a launch \(k_1,-k_1\) pair. So the signed launch test succeeds, but iterating the isolated doubled packets is a dead end for this datum. There is no lower bound for repeated gains on summable time intervals, no singularity, and no exclusion of any `EulerGlobalSol`. No Lean theorem settling either direction was obtained.
