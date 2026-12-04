REPORT:

The adjacent-interaction decoder works for the specified entangled vector. In the ternary model, write \(f_j=\mathrm{digit}_j-1\), \(\Omega=1\), and
\[
x=\sum_{j\ge0}\frac{f_jf_{j+1}}{j+1}.
\]
I obtain decoders \(B_M\) in the operator-norm closure of the polynomials in \(W\) such that \(\|B_Mx-\Omega\|=O(M^{-1/2})\). Thus \(x\) is cyclic. The estimate is for the actual carry operators, not just their carry-free replacements. This is a mathematical partial result, not a Lean proof of `answer_P` or `answer_notP`.

**1. Carry-free bonds.** Use normalized counting measure on each digit. On one digit let \(N(v_0,v_1,v_2)=(0,v_0,-v_1)\), \(F=-I+N-3N^2\), and on adjacent digits let \(H_j=F_jF_{j+1}\). Put \(U=F+I\), so \(U^3=0\). Then
\[
H_j-I=-U_j-U_{j+1}+U_jU_{j+1}.
\]
Every monomial in its fifth power has degree at least five in two commuting variables whose cubes vanish. Thus \((H_j-I)^5=0\); its fourth power is \(6U_j^2U_{j+1}^2\ne0\).

Writing \(\omega(Z)=\langle\Omega,Z\Omega\rangle\), we have \(F1=(-1,0,1)=f\), so \(\omega(F)=0\). For \(A=H_j,\ B=H_{j+1}\), both \(\langle A\Omega,B\Omega\rangle\) and \(\omega(AB)\) vanish by factoring out an endpoint digit with mean zero. Hence the mixed \(st\) coefficient of \(\|e^{-sA}e^{-tB}\Omega\|^2\) is zero. The single-bond quadratic coefficient is \(20/9\): it is \(\|f\|^4+\omega(F^2)^2\), with \(\|f\|^2=2/3\) and \(\omega(F^2)=-4/3\).

For every finite interval \([a,b]\), uniformly for \(0\le s_j\le\epsilon\) with a fixed sufficiently small \(\epsilon>0\),
\[
\left\|\prod_{j=a}^b e^{-s_jH_j}\Omega\right\|^2
\le \exp\left(C\sum_{j=a}^b s_j^2\right). \tag{1}
\]
Indeed, set \(P_j=e^{-s_jH_j}\) and \(\Delta_j(Z)=P_j^*ZP_j-Z\). The squared norm is \(\omega(\prod_j(\mathrm{id}+\Delta_j)(I))\), since the \(P_j\) commute. Expand over subsets of bonds. Each subset's weight factors over its consecutive runs: distinct runs act on disjoint digit sets and \(\Omega\) is a product vector.

A singleton run has absolute weight at most \(C_0s_j^2\), by the exponential series and \(\omega(H_j)=0\). A run of length \(r\ge2\) starting at \(i\) has absolute weight at most \(K^rs_i\cdots s_{i+r-1}\), since \(\|\Delta_j\|\le Ks_j\) for \(s_j\le1\). Choose \(K\epsilon<1\). Summing over starts and lengths, the total absolute weight of the nonsingleton runs is at most
\[
\frac{K^2}{1-K\epsilon}\sum_i s_i s_{i+1}
\le \frac{K^2}{1-K\epsilon}\sum_i s_i^2.
\]
The sum over compatible collections of runs is bounded by the product of \(1+|\mathrm{weight}|\) over all runs, proving (1). The same norm bound, multiplied by \(\|\xi\|^2\), holds on any \(\xi\) constant on the active digits and tensorized with an arbitrary tail.

**2. Carry replacement.** Use the normalized powers \(X_j\) from the research log. Write \(t_j=2^{-2\cdot3^j}\); in digit \(j\), \(X_j(v_0,v_1,v_2)=(qv_2,v_0,-v_1)\) with \(q=t_jX_{j+1}\) and \(\|X_{j+1}\|=1\). Define
\[
D(X)=I+X-X^2,\qquad R_j=(-I-X_j^2)D(X_j)^{-1},\qquad A_j=R_jR_{j+1}.
\]
All these \(R_j,A_j\) belong to the commutative norm-closed polynomial algebra of \(W\): \(X_j\) is a scalar multiple of a positive power of \(W\), and \(D(X_j)^{-1}\) has a norm-convergent Neumann series because \(X_j^2-X_j\) is quasinilpotent.

There are two distinct facts needed about the replacement:
\[
\delta_j:=\|A_j-H_j\|=O(t_j),\qquad
(A_j-H_j)(1_j\otimes1_{j+1}\otimes h)=0 \quad\text{for every tail }h. \tag{2}
\]
For the norm bound, \(\|X_j-N_j\|\le t_j\), \(D(N_j)^{-1}=I-N_j+2N_j^2\), and \(\|D(X_j)-D(N_j)\|\le3t_j\). Thus the inverses are uniformly bounded for large \(j\), and \(R_j=F_j+O(t_j)\) by the inverse difference identity and \(F_jD(N_j)=-I-N_j^2\). Multiplying gives the bound on \(\delta_j\). For the exact identity, direct multiplication gives
\[
D(X_j)(-h,0,h)=(-I-X_j^2)(h,h,h)=(-h+qh,-h-qh,0).
\]
Consequently \(R_j(1_j\otimes h)=f_j\otimes h\) for arbitrary \(h\). Applying this first at \(j+1\), then at \(j\), proves (2).

Now let \(\xi\) be constant on the digits through \(b+1\), with arbitrary tail thereafter. Write \(E_j=e^{-s_jA_j}\), \(S=\sum_{j=a}^b s_j^2\), and choose \(L\ge1\) bounding all \(\|A_j\|,\|H_j\|\). I claim
\[
\left\|\prod_{j=a}^b E_j\,\xi\right\|\le e^{C_1 S}\|\xi\|
\qquad(0\le s_j\le\epsilon). \tag{3}
\]
Telescope the difference from \(\prod P_j\) with actual factors on the left and ideal factors on the right. At replacement \(i\), let \(g=\prod_{k=i+2}^b P_k\,\xi\). It is still constant on \(i,i+1\), and (1) gives \(\|g\|\le e^{CS}\|\xi\|\). The exponential series and the telescoping bound \(\|A_i^n-H_i^n\|\le nL^{n-1}\delta_i\) give
\[
\|E_i-P_i\|\le C\delta_i s_i,\qquad
\|E_i-P_i+s_i(A_i-H_i)\|\le C\delta_i s_i^2.
\]
By (2) the linear term kills \(g\). Splitting \(P_{i+1}g=g+(P_{i+1}-I)g\) therefore bounds the replacement error before the left factors by
\[
C\delta_i(s_i^2+s_is_{i+1})e^{CS}\|\xi\|,
\]
taking \(s_{b+1}=0\). The actual left factors cost at most \(e^{L\epsilon i}\), and \(\sup_i e^{L\epsilon i}\delta_i<\infty\) by (2). Summing the errors gives at most \(C'Se^{CS}\|\xi\|\), which together with (1) proves (3). The exact blank-digit identity in (2) is what prevents a first-order carry error.

**3. The actual cutoff and decoder.** There is a uniform large-time single-bond bound
\[
\|e^{-sA_j}\|\le D_0 e^{-s/2}\qquad(s\ge0,\ \text{all }j). \tag{4}
\]
Indeed, \(\|(A_j-I)^5\|\to0\) by (2) and the carry-free fifth-power identity. For large \(j\) this norm is at most \(2^{-5}\); splitting powers into blocks of five gives \(\|(A_j-I)^n\|\le D_0\,2^{-n}\) uniformly in those \(j\). For each remaining \(j\), \(A_j-I=WC_j\) for a bounded \(C_j\) commuting with \(W\): this follows from \(R_j+I=(X_j-2X_j^2)D(X_j)^{-1}\). Quasinilpotence of \(W\) gives the same power estimate after enlarging \(D_0\) for finitely many \(j\). The exponential series proves (4).

Set \(L_M=\sum_{j<M}A_j/(j+1)\) and \(h_k=\sum_{r=1}^k1/r\). By (2), \(x_M=L_M\Omega\) is exactly the partial sum of \(x\). Its remainder \(y_M=x-x_M\) is constant on digits \(0,\ldots,M-1\), but **not** on digit \(M\). Orthogonality of distinct bonds, by the unpaired endpoint, gives
\[
\|y_M\|^2=\frac49\sum_{j\ge M}(j+1)^{-2}\le\frac{4}{9M}.
\]

For \(M\ge2\) and \(0<u\le\epsilon(M-1)\), take \(k=\lceil u/\epsilon\rceil\le M-1\). In \(e^{-uL_M}\), move the crossing bond \(M-1\) to the left using commutativity and bound it in operator norm by \(e^{L\epsilon}\). Bound the head \(j<k\) by (4). Only the interior bonds \(k\le j\le M-2\) are applied directly to \(y_M\) using (3). They have small parameters and \(\sum_{j\ge k}u^2/(j+1)^2\le u^2/k\le\epsilon u\). Thus
\[
\|e^{-uL_M}y_M\|
\le e^{L\epsilon}D_0^k e^{-u h_k/2+C_1\epsilon u}\|y_M\|.
\]
The multiplier has an integrable majorant independent of \(M\): \(k\le1+u/\epsilon\) and \(h_k\ge\log(1+u/\epsilon)\).

For \(u>\epsilon(M-1)\), use (4) on every bond. The integral of the resulting operator-norm majorant is
\[
\int_{\epsilon(M-1)}^\infty D_0^M e^{-u h_M/2}\,du
=\frac{2D_0^M}{h_M}e^{-\epsilon(M-1)h_M/2},
\]
uniformly bounded in \(M\) since \(h_M\to\infty\).

It follows that \(B_M=\int_0^\infty e^{-uL_M}\,du\) converges in operator norm for each \(M\), belongs to the closed polynomial algebra of \(W\), and satisfies \(B_ML_M=I\) by integration of the derivative. The two integral estimates give \(\|B_My_M\|\le C\|y_M\|\) with \(C\) independent of \(M\). Hence
\[
\|B_Mx-\Omega\|=\|B_My_M\|\le \frac{2C}{3\sqrt M}.
\]
This puts \(\Omega\) in \(K_W(x)\); since \(\Omega\) is cyclic as stated in the log, \(K_W(x)=H\).

The line succeeds for this vector without assuming independence across the cutoff. What it does not supply is a decoder for an arbitrary nonzero input: the remainder here is exactly constant on the first \(M\) digits, the property used in (3). Neither cyclicity of every nonzero vector for \(W\) nor either requested Lean theorem follows.
