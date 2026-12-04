REPORT:

The proposed uniform obstruction is false for the ternary \(W\). Writing \(d=3^m\), I obtain
\[
0<\eta_m\le \frac{\sqrt3-1}{4d}\,2^{-2d/9}\qquad(m\ge2).
\]
Thus \(\eta_m\to0\), even using witnesses with \(\|u\|^2=1/2\) exactly. This rules out the proposed \(\limsup\eta_m>0\) argument. It does not decide whether \(W\) has a balanced split, and I have no Lean proof of `answer_P` or `answer_notP`.

**Exact head compression.** Put \(b_0=1\), \(b_s=\prod_{i=0}^{s-1}w(i)\), and \(r=|b_{d-1}|\lambda_m\). Since \(|w(i)|=2^{-3^{v_3(i+1)}}\), write
\[
E(k)=-\log_2|b_k|
=k+\sum_{\ell\ge1}2\cdot3^{\ell-1}\left\lfloor k/3^\ell\right\rfloor .
\]
Every block of length \(k\) contains at least \(\lfloor k/3^\ell\rfloor\) multiples of \(3^\ell\) for each \(\ell\). The block starting at zero attains all these minima, as do starts congruent to zero modulo \(3^L>k\). Hence \(\|W^k\|=|b_k|\). In particular \(\|W^{d+j}\|=r|b_j|\) for \(0\le j<d\), since \(E(d+j)=E(d)+E(j)\).

For a head vector \(u=(u_0,\ldots,u_{d-1})\), define
\[
c_h=\sum_{0\le s,s+h<d}\frac{b_{s+h}}{b_s}\,u_s\overline{1-u_{s+h}},
\qquad
D_h=\begin{cases}|b_h|&h\ge0,\\3|b_{d+h}|/r&h<0.\end{cases}
\]
The normalized residuals are exactly \(|c_h|/(dD_h)\) for \(1-d\le h<d\), together with zero at \(k=d\). Indeed, each wrap past the last head residue contributes \(b_{d-1}\) and one tail weight. The first tail moment is zero by symmetry of the two signs at the first non-two digit. The second moment is \(-\lambda_m^2/3\): starting at tail residue zero gives \(-\lambda_m^2\), and residues one and two give opposite products with the same deeper tail weight. Thus \(k=j<d\) retains only the no-wrap diagonal \(h=j\), and \(k=d+j\) retains only the two-wrap diagonal \(h=j-d\), empty when \(j=0\).

**Why the bound vanishes.** Take \(n=d/3\), \(s=n-1\), \(t=(d-1)/2\). Set \(u_i=1\) for \(i>t\), and zero for \(i\le t\) except at
\[
u_s=a=(1-\sqrt3)/4,\qquad u_t=b=(1+\sqrt3)/4.
\]
Since \(a+b=a^2+b^2=1/2\), both the mean and the mean square are \(1/2\); in particular \(c_0=0\).

On any positive diagonal only the term starting at \(s\) can contribute, and only for \(1\le h\le t-s=(n+1)/2\). Its normalized weight before the factor \(1/d\) is \(2^{-\Delta(s,h)}\), where
\[
\Delta(i,j)=E(i+j)-E(i)-E(j).
\]
The floor formula expresses \(\Delta(i,j)\) as the sum of \(2\cdot3^{\ell-1}\) over those \(\ell\) for which the residues of \(i,j\) modulo \(3^\ell\) add to at least \(3^\ell\). Adding \(h\) to \(s=n-1\) always produces such a carry modulo \(n\), so \(\Delta(s,h)\ge2n/3\). At \(h=n/3\) this is the only carry, and \(s+h<t\), so \(1-u_{s+h}=1\). Since \(|1-u_{s+h}|\le1\) throughout the contributing range, the largest positive-diagonal residual is exactly \(|a|2^{-2n/3}/d\).

On a negative diagonal write \(h=j-d\). Each contributing input \(i\) satisfies \(i+j\ge d\), so there is a carry modulo \(d\). Consequently
\[
r\left|\frac{b_{i+j-d}}{b_i b_j}\right|=2^{-\Delta(i,j)}\le2^{-2n}.
\]
Cauchy–Schwarz and \(\|u\|=\|1-u\|=1/\sqrt2\) bound the normalized residual by \(2^{-2n}/6\), including the second-tail-moment factor \(1/3\). This is smaller than the positive-diagonal maximum, since \(d=3n\le2^{4n/3}\) for these \(n\ge3\) and \(|a|>1/6\). Thus the displayed upper bound on \(\eta_m\) is the **exact maximum residual of this witness**, attained at \(k=d/9\); it is not asserted to be the minimum.

**Certified small-head bounds.**
\[
\frac{324}{135625}\le\eta_1\le\frac{349}{14400},\qquad
\frac{1920000000000000000}{80230584082074071315052341}
\le\eta_2\le\frac1{576}.
\]
The upper bounds follow by substitution into the diagonal formula, respectively with
\[
(1/10-i/4,\ 1/2+i/2,\ 9/10-i/4),\qquad
(0,0,0,-1/9,1/2,10/9,1,1,1).
\]
Both meet the mean and norm constraints; their largest residuals occur at \(h=-2,-6\), respectively.

For the lower bounds, fix \(R>0\), put \(B_s=|b_s|R^s\), and set
\[
A=\sum_s\binom{d-1}{s}B_s,\quad
B=\sum_s\binom{d-1}{s}/B_s,\quad C=\sum_h D_hR^h .
\]
Form polynomials \(F,G\) with coefficients \(F_t=b_tR^t\overline{1-u_t}\) and \(G_{d-1-s}=u_s/(b_sR^s)\). Their product has coefficient \(c_hR^h\) at degree \(d-1+h\). For multiplicative Mahler measure \(M\), the root factorization gives \(|[z^j]F|\le\binom{d-1}{j}M(F)\), and likewise for \(G\). Hence \(BM(F)\ge\sum|1-u_t|\ge d/2\) and \(AM(G)\ge\sum|u_s|\ge d/2\). Also \(M(FG)\) is at most the supremum of \(|FG|\) on the unit circle, hence at most \(\sum_h|c_h|R^h\). Combining gives \(\eta_m\ge d/(4ABC)>0\). Substitution of \((d,R)=(3,3),(9,5)\) gives the fractions above.

The obstruction to extracting a balanced split from the exponentially good witnesses is visible in their limit. On each fixed residue class modulo \(3^\ell\), the proportion of indices above \(t\) tends to \(1/2\), and the two exceptional entries change the class average by a quantity tending to zero. By density of cylinder functions the witnesses converge weakly to the constant \(1/2\). Its squared norm is \(1/4\), not \(1/2\), so even the degree-zero vanishing moment is lost in the limit.
