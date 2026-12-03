REPORT:

The fixed-cloud rotation construction forces a growing doubling constant **before the depth needed for the stretch contradiction**. More precisely, let \(U\subset e_0^\perp\) consist of unit vectors, let \(hU\) have separation at least \(s>0\), and assume \(h^2\le s/(16D)\). Suppose \(hU\) does not embed into \(\mathbb R^{k-1}\) with distortion \(2D\). For every positive integer \(m\le k\) with \(8m^{3/2}\le D\), the full vertex set of the balanced transported construction must have doubling constant \(b\) satisfying
\[
 b^5\ \ge\ \left(\frac{3^{3/4}}{2}\right)^m .
\]
The obstruction is a single depth containing a copy of the binary \(m\)-cube with distances comparable to the square root of Hamming distance. It does not assume fresh axes or pathwise orthogonality.

**Stretch recurrence.** Write a parent’s endpoints as \(z\pm LQe_0\) and its tips as \(z+LhQu\), \(u\in U\). Normalize a proposed chart to have distance factors in \([1,D]\). Let \(A\) be the stretch of the parent chord, put \(q=s/(16D)\), and let \(g=(1-q)^{-1/2}\). These are well-defined: the cloud has at least two points, so \(s\le2h\), whence \(h\le1/(8D)\) and \(q<1\).

If every endpoint-to-tip stretch were at most \(gA\), each tip image would be within \(LB\sqrt{1+h^2}\) of both endpoint images, where \(B=\min(D,gA)\). The endpoint images are \(2LA\) apart. Measured from their midpoint along their chord, every tip image therefore has longitudinal coordinate of absolute value at most
\[
 L(B\sqrt{1+h^2}-A)
 \le LB\big(\sqrt{1+h^2}-\sqrt{1-q}\big)
 \le LD(h^2+q)\le Ls/8 .
\]
The penultimate inequality follows by rationalizing the difference of square roots. Projecting off this chord loses at most \(Ls/4\) in distance for each pair of tip images. Since distinct source tips are at least \(Ls\) apart, the projection retains distance factors in \([3/4,D]\). This gives a chart of \(hU\) into \(\mathbb R^{k-1}\) of distortion at most \(4D/3\), a contradiction. Thus some child has stretch \(>gA\). Transporting the frame preserves this recurrence exactly.

**Packing in a fixed-endpoint subtree.** Put \(e=e_0\), \(c=(1+h^2)^{-1/2}\), and \(\beta=hc\). Always retain the same endpoint when passing to a child. At depth \(N\) the other endpoints, up to one common translation, rotation and positive scale, are precisely
\[
 R_{u_1}\cdots R_{u_N}e,\qquad u_j\in U .
\]
Indeed the child vector from the retained endpoint is \(LQ(e+hu)=L\sqrt{1+h^2}\,QR_u e\); its length relative to the full parent chord is \(\sqrt{1+h^2}/2\), independent of \(u\).

Choose \(m\) pairs \(u_i,v_i\in U\), writing \(d_i=\|u_i-v_i\|\) and \(w_i=(u_i-v_i)/d_i\), such that
\[
 |\langle w_i,w_j\rangle|<1/(2D)\qquad(i\ne j).
\]
To choose the next pair, project onto the span of the preceding \(w_j\). Its dimension is at most \(k-1\). If the projection retained at least \(1/(2D)\) of the length of every secant, the projection itself would give the forbidden chart. Thus some normalized secant has projection norm \(<1/(2D)\), as required.

Use a block of \(t_i=\lceil 2/d_i\rceil\) consecutive copies of either \(R_{u_i}\) or \(R_{v_i}\), one binary choice per block. This equalizes the first-order displacements even if the secant lengths vary greatly. Since \(s/h\le d_i\le2\), the common depth \(N=\sum_i t_i\) satisfies
\[
 2\le t_i d_i\le4,\qquad N\le4mh/s,\qquad
 Nh\le m/(4D)\le1/(32\sqrt m).
\]

Here is the error estimate that allows the rotations not to commute. In operator norm,
\[
 \|R_u-I\|=\sqrt{2-2c}\le h,\quad
 (R_u-R_v)e=\beta(u-v),\quad
 \|R_u-R_v\|\le3\beta\|u-v\|.
\]
For the last inequality, the rotation formula is
\[
 R_u=I+(c-1)(e\otimes e+u\otimes u)
        +\beta(u\otimes e-e\otimes u).
\]
The difference of the \(u\otimes u\) terms has norm at most \(2\|u-v\|\); the difference of the skew terms before multiplication by \(\beta\) has norm \(\|u-v\|\), since \(u-v\perp e\). Also \(1-c\le\beta\).

Telescope the difference of two words one changed letter at a time. A term with prefix \(P\) and suffix \(T\) is, up to sign, \(P(R_u-R_v)Te\). It differs from \(\beta(u-v)\), with the same sign, by at most \(3Nh\beta\|u-v\|\): a product of \(j\) rotations differs from \(I\) by at most \(jh\), and \(P\) is an isometry. Consequently, for words differing in \(H\) blocks the ideal difference is \(\sum_i a_iw_i\), where the \(H\) nonzero coefficients have \(|a_i|=t_i\beta d_i\in[2\beta,4\beta]\). The total error is at most
\[
 12Nh\beta H\le (3/8)\beta\sqrt H .
\]
By the pairwise inner product bound and \(2|a_i a_j|\le a_i^2+a_j^2\), the off-diagonal contribution to the ideal squared norm is at most \((m-1)/(2D)\sum_i a_i^2\) in absolute value. Thus the ideal norm lies between \(\sqrt{2}\,\beta\sqrt H\) and \(4\sqrt{3/2}\,\beta\sqrt H\). Including the error gives the claimed cube estimate:
\[
 \beta\sqrt H\ \le\ \operatorname{dist}(\text{normalized endpoints})\
 \le\ 6\beta\sqrt H .
\]

All these endpoints lie in the open ball of radius \(8\beta\sqrt m\) about the all-zero word, in the common level normalization. Greedily select words, deleting the Hamming ball of radius \(\lfloor m/4\rfloor\) after each selection. Each deletion removes at most
\[
 \sum_{j\le m/4}\binom mj\le 3^{m/4}(1+1/3)^m
\]
words, by weighting the binomial sum by \(3^{-j}\). This leaves at least \((3^{3/4}/2)^m\) selected words with mutual endpoint distances \(>\beta\sqrt m/2\). Five doubling iterations cover the original ball by at most \(b^5\) open balls of radius \(\beta\sqrt m/4\), each containing at most one selected endpoint. This proves the bound for the **full** vertex set: allowing covering centers from other depths cannot defeat the separation.

Finally, \(Nq\le mh/(4D)\le1/32\), so Bernoulli’s inequality gives \(g^N\le(1-Nq)^{-1/2}<2<D\). The packing is therefore already present before the guaranteed gain \(g^n\) reaches \(D\).

Since \(3^{3/4}/2>1\), this rules out a uniform doubling bound as both \(k\) and \(D\) grow for the specified fixed cloud and plane-rotation update under the stretch hypotheses. It is an obstruction to this construction, not to adaptive clouds or other frame updates. Neither `answer_P` nor `answer_notP` was proved.
