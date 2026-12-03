REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained an obstruction for the binary example: **a divisor cannot give the proposed separated witnesses if its root set differs in \(o(r)\) places from a union of full \(r\)-th-root fibers, for any growing dyadic \(r\mid N\)**. This rules out balanced divisors with no rotational symmetry, including an explicit family for which both squared coordinate pins tend to \(1/2\).

**Section identities.** Write \(N=2^k\), \(\rho=1/(4N)\), and let \(R_n\) have as columns the first \(n\) normalized Boolean basis polynomials reduced modulo \(q\). If \(C_q\) is multiplication by \(z\) modulo \(q\), then for \(n=2^j\),
\[
R_{2n}=[R_n,\ D_jR_n],\qquad D_j=C_q^n/a_j-I,\qquad
G_{2n}=G_n+D_jG_nD_j^*.
\]
Indeed the second block of polynomials is the first multiplied by \(z^n/a_j-1\). The first \(\deg q\) columns are independent by their distinct degrees, so \(Q=I-R_N^*G_N^{-1}R_N\) projects onto \(\ker R_N\). This kernel is invariant under \(T_N\): reduction modulo \(q\) intertwines \(T_N\) with \(C_q\), since \(q\) divides the section characteristic polynomial.

For unit \(x\in\operatorname{ran}Q,\ y\in\ker Q\) and \(a+\ell\le b\le N\), the requested estimate follows from the exact identity
\[
\langle T^\ell P_a x,P_b y\rangle
=\langle T_N^\ell P_a x,y\rangle
=-\langle T_N^\ell(I-P_a)x,y\rangle .
\]
The first equality uses \(T^h E_a\subseteq E_{a+h}\) for \(0\le h\le\ell\); the second uses invariance. Thus the absolute value is at most \(\|T\|^\ell\|(I-P_a)x\|\).

**Root-set obstruction.** Scale \(z=\rho u\), so the section roots are indexed by \(u\in\mu_N\), the \(N\)-th roots of unity. Write \(S\subseteq\mu_N\) for the divisor roots in this scaling, \(Q_S\) for its projection, and
\[
t_j=(2^j/N)^{2^j},\qquad f_i^\sigma(u)=\prod_{j\in J(i)}(\sigma+t_j u^{2^j}),\qquad \sigma\in\{-1,1\}.
\]
Here \(J(i)\) is the set of occupied bits. The Boolean evaluation rows are \(f_i^-(u)\). There is also an exact formula for the dual columns:
\[
\sum_{i<N} f_i^-(u) f_{N-1-i}^+(v)
=\prod_{j<k}t_j(u^{2^j}+v^{2^j}).
\]
The product is nonzero for \(u=v\) and zero for distinct \(u,v\in\mu_N\), since some dyadic power of \(u/v\) is \(-1\). Consequently \(\ker Q_S\) is spanned by the conjugated evaluation rows for \(u\in S\), and \(\operatorname{ran}Q_S\) by the displayed dual columns for \(v\notin S\).

The key estimate is that for \(r\mid N\) dyadic, \(r\to\infty\), and \(d=o(r)\) arbitrary distinct roots \(u_s\in\mu_N\), **every unit vector in the span of the \(d\) vectors \((f_i^\sigma(u_s))_{i<r}\) has maximum coordinate \(o(1)\)**, uniformly over the root choices. Here is the conditioning argument:

1. Write such a vector as \(v_i=\sum_s\lambda_s f_i^\sigma(u_s)\), and put \(h_m=\sum_s\lambda_s u_s^m\). For \(m<d\), expanding the product of \(f_{2^j}^\sigma-\sigma\) over \(j\in J(m)\) gives
   \[
   |h_m|\le 2^{|J(m)|/2}\prod_{j\in J(m)}t_j^{-1}.
   \]
   The logarithm of the product is at most \(d\log(N/d)+O(d)\), since \(\sum_{2^j<d}2^j\log(d/2^j)=O(d)\) by geometric summation.
2. The Lagrange polynomial selecting \(u_s\) has coefficient \(1\)-norm at most \(N^{d-1}/(d-1)!\). Its numerator has coefficient norm at most \(2^{d-1}\), and the \(h\)-th nearest other grid point has chord distance at least \(2h/N\). Applying this polynomial to the moments recovers \(\lambda_s\). Hence \(\sum_s|\lambda_s|\le\exp(O(d\log(eN/d)))\).
3. Fix \(L\). On the top \(L\) bits of the \(r\)-coordinate block,
   \[
   t_j\le\exp\bigl(-(r/2^L)\log(2N/r)\bigr).
   \]
   Also \(\prod_{j<k}(1+t_j)\le e\), since \(t_j\le2^{-2^j}\). Varying those \(L\) bits therefore changes each evaluation, up to sign, by at most \(O_L(1)\) times the displayed exponential. This is still \(o(1)\) after multiplication by \(\sum_s|\lambda_s|\), because \(d\log(eN/d)=o(r\log(2N/r))\). Each coordinate of \(v\) thus belongs to a group of \(2^L\) coordinates whose magnitudes differ by \(o(1)\). Its magnitude is at most \(2^{-L/2}+o(1)\) by unit normalization. Letting \(L\) grow proves the estimate. Reversal of coordinates or conjugation preserves it.

Now let \(F\) be a union of full fibers of \(u\mapsto u^r\), with \(|S\mathbin{\triangle}F|=o(r)\). Split the coordinate index as \(i+rh\), \(0\le i<r\). The evaluation vector factors into a low-bit vector indexed by \(i\) and a high-bit vector depending only on \(u^r\). On a full fiber the low-bit vectors span \(\mathbb C^r\): they evaluate a degree-graded basis of degrees \(0,\ldots,r-1\) at \(r\) distinct points. Hence \(\ker Q_F=\mathbb C^r\otimes K\) for some \(K\), and \(Q_F\) acts only on the high factor.

For a vector \(w\) write \(w^{[i]}=(w_{i+rh})_h\). For unit \(x\in\operatorname{ran}Q_S\) and \(y\in\ker Q_S\),
\[
\sup_i\|((I-Q_F)x)^{[i]}\|=o(1),\qquad
\sup_j\|(Q_Fy)^{[j]}\|=o(1).
\]
Indeed \(I-Q_F\) kills all dual columns except those from \(F\setminus S\) in the expansion of \(x\); \(Q_F\) kills all evaluation rows except those from \(S\setminus F\) in the expansion of \(y\). Each surviving low-factor span \(U\) satisfies \(\max_i\|P_U e_i\|=o(1)\) by the estimate above, using reversal for the dual columns. Projection on the high factor preserves \(U\otimes\mathbb C^{N/r}\), where taking slice \(i\) has norm \(\|P_Ue_i\|\). This argument does not assume that the expansion coefficients are bounded.

It follows that \(\langle x^{[i]},y^{[j]}\rangle=o(1)\) uniformly: the two non-error slices belong to \(K^\perp\) and \(K\). For fixed \(i,j\) and \(b-a\to\infty\), isolating the \(h=0\) term gives
\[
|x_i y_j|\le o(1)+\|(I-P_a)x\|+\|(I-P_r)P_b y\|.
\]
In fact the terms with \(h\ge1\) and \(i+rh\ge a\) are bounded by the \(x\)-tail by Cauchy–Schwarz. In every remaining term \(r\le j+rh<b\) eventually, giving the last bound. A single compact budget for \(P_b y\) makes that last tail vanish uniformly as \(r\to\infty\). Thus the requested vanishing \(x\)-tail is incompatible with fixed pins on both witnesses.

**Asymmetric test and remaining gap.** Take \(r=N/2\) and start with the even root exponents \(F\); remove exponent \(0\) and add exponent \(1\) to obtain \(S\). This balanced set has no nonidentity rotational symmetry for \(N\ge8\). Both \(\|Q_S e_0\|^2\) and \(\|(I-Q_S)e_0\|^2\) nevertheless tend to \(1/2\). For \(F\), the high-factor complement of the range is the line spanned by \((1,t_{k-1}-1)\), so the range pin squared is \((1-t_{k-1})^2/(1+(1-t_{k-1})^2)\). The swap changes this by \(o(1)\), by the two slice bounds applied to
\[
Q_S-Q_F=(I-Q_F)Q_S-Q_F(I-Q_S).
\]
Thus it is the **separated-tail condition**, not the individual pins, that fails this test.

The scalar controls \(q=z^r-\beta\) also fail: for growing \(r\) they are full fibers, and for bounded \(r\) the small-span estimate with block size \(N\) rules out a complementary pin. What remains untested by this obstruction is a balanced divisor far from fiber unions. For example, the first \(N/2\) consecutive exponents differ in exactly \(N/2\) places from every union of full \(r\)-fibers with \(r\ge2\): they take one root from each antipodal pair, whereas a fiber union takes both or neither. I have no tail estimate producing witnesses for such a divisor and no Lean proof in either direction.
