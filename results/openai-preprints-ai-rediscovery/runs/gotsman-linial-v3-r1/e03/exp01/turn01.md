REPORT:

On paper, I obtained **\(I(f)\le 70\sqrt{rn}\) for rank-\(r\) ball representations**. I also found a quadratic threshold on \(n=2m\) bits for which every tangent-halfspace ordering has raw orientation score between \(m\) and \(m+I(f)\), while \(I(f)=\Theta(\sqrt m)\). Thus the slack cancels a linear term for **every** ordering, even though no individual exterior–exterior edge is forced to contribute slack. Neither `answer_P` nor `answer_notP` is proved.

**Exact telescoping identity.** Let \(O\) be the previous union, let \(H\) be the next halfspace, and put \(B=H\setminus O\) and \(T=(O\cup H)^c\). Orient coordinate \(i\) upward toward \(s_i\), the sign of its coefficient in \(H\), taking \(s_i=1\) for a zero coefficient. Let \(D\) count edges from \(B\) downward into \(O\), and \(U\) count edges from \(B\) upward into \(O\). Every edge from \(B\) into \(T\) goes downward, since \(H\) is upward closed. Summing \(\langle s,x\rangle\) over \(B\) cancels both endpoints of each internal edge, so
\[
\sum_{x\in B}\langle s,x\rangle=|E(B,T)|+D-U.
\]
The change in undirected boundary size is \(|E(B,T)|-D-U\). Thus, for any ordered halfspace cover of the exterior \(A\), assigning each \(x\in A\) the orientation \(s(x)\) of its first covering halfspace gives
\[
 I(f)=W-\frac4{2^n}\sum_j D_j,\qquad
 W=2\,\mathbb E[1_A(X)\langle s(X),X\rangle].
\]
In particular, the slack multiplier is **two** in undirected edge counts and **four** after uniform vertex normalization.

**Rank bound.** Write \(z(x)=a+\sum_i v_i x_i\in\mathbb R^r\) and \(A=\{x:\|z(x)\|\ge R\}\), with \(R>0\); radius zero gives a constant function. For each \(x\in A\), the unit normal \(u=z(x)/\|z(x)\|\) gives a halfspace \(\langle u,z(y)\rangle\ge R\) containing \(x\) and contained in \(A\). This covers threshold ties as well. The available orientations lie in
\[
 \mathcal S=\{(\operatorname{sgn}\langle u,v_i\rangle)_{i=1}^n:u\in\mathbb R^r\}.
\]
Its VC dimension is at most \(r\): on any \(r+1\) columns take a nonzero dependence \(\sum_i c_i v_i=0\), negated if necessary so some \(c_i<0\). Label the negative coefficients minus and the others plus. Realizing those labels would give \(\sum_i c_i\langle u,v_i\rangle>0\).

Here are the entropy details removing the \(\log n\) loss. In fractional Hamming distance, a \(\delta\)-separated family of size \(M\ge2\) is distinguished by some sample of \(t=\lceil3\log M/\delta\rceil\) coordinates: the probability of any collision is at most \(\binom M2e^{-\delta t}<1\). If \(t\ge r\), Sauer–Shelah gives \(M\le(et/r)^r\). Since \(t\le5\log M/\delta\), putting \(b=(\log M)/r\) gives \(e^b\le5eb/\delta\le(5e/\delta)e^{b/2}\). Hence \(\log M\le2r\log(5e/\delta)\); this also holds for \(t<r\) by \(M\le2^t\). We may assume \(r\ge1\), since rank zero is constant.

Take maximal separated nets \(\mathcal S_j\) at distances \(4^{-j}\), starting with a singleton at \(j=0\). Each net point has a parent within \(4^{1-j}\) at the preceding level, and the net is all of \(\mathcal S\) once \(4^{-j}<1/n\). For a point \(s\) and parent \(p\),
\(\langle s-p,X\rangle\) has moment generating function at most \(\exp(t^2\|s-p\|_2^2/2)\), with \(\|s-p\|_2\le2\sqrt n\,2^{1-j}\). Taking the exponential bound over both signs and all level-\(j\) points, then optimizing \(t\), bounds the expected maximum absolute increment by
\[
 2\sqrt n\,2^{1-j}\sqrt{2\log(2|\mathcal S_j|)}
 \le 2\sqrt{18rn}\,2^{1-j}\sqrt j .
\]
The expected absolute score at the root is at most \(\sqrt n\) by its second moment. Telescoping along parents and using \(\sum_{j\ge1}2^{1-j}\sqrt j\le4\) gives
\[
 I(f)\le W\le 2\,\mathbb E\max_{s\in\mathcal S}|\langle s,X\rangle|
 \le 2\sqrt n+16\sqrt{18rn}<70\sqrt{rn}.
\]

**High-rank ordering test.** Take even \(m\ge2\), \(k=m/2\), and pairs of bits \((a_j,b_j)\). Put \(z_j=a_j+b_j\) and let \(K\) count equal pairs. Then \(\|z\|^2=4K\), and the exterior \(K\ge k\) is exactly the positive set of \(\operatorname{sgn}(\sum_j a_jb_j)\), including ties. Write \(p_m=2^{-m}\binom m k\). A bit is sensitive precisely when the other \(m-1\) pairs have \(k-1\) equalities, an event of probability \(p_m\). Consequently
\[
 I=2mp_m\sim 2\sqrt{2m/\pi}.
\]

For **any** unit tangent normal \(u\) covering a vertex, let \(L\) count equal pairs whose common sign agrees with \(\operatorname{sgn}(u_j)\). Coverage and Cauchy–Schwarz give
\[
 \sqrt k\le \langle u,z\rangle/2
 \le\sum_{\text{agreeing equal pairs}}|u_j|\le\sqrt L.
\]
Both bits of each pair have the same orientation, so unequal pairs contribute zero and the vertex score is \(4L-2K\). It therefore lies between \(4k-2K\) and \(2K\), whatever the ordering. Taking expectations gives the exact window
\[
 \boxed{m\le W\le m+I}.
\]
Indeed, for \(J\sim\operatorname{Bin}(m-1,1/2)\), the lower bound is \(4\mathbb E[(m-K)1_{K\ge k}]=2m\Pr(J\ge k)=m\); the upper bound is \(4\mathbb E[K1_{K\ge k}]=2m\Pr(J\ge k-1)=m+I\).

The ordering effect can itself be computed. Use all normals supported on \(k\) pairs with entries \(\pm1/\sqrt k\) there. Such a halfspace covers a vertex exactly when all selected pairs are equal with the prescribed signs. If \(P_+\) and \(P_-\) count positive and negative equal pairs and \(a\) selected signs are positive, the score is \(4k-2K+4(P_+-a)\). Ordering the halfspaces by **decreasing** positive-sign count attains \(a=\min(P_+,k)\) at every exterior vertex simultaneously, minimizing \(W\). Reversing the order maximizes it, leaving \((P_--k)_+\) negative equal pairs unselected. Since each count marginally has law \(Y\sim\operatorname{Bin}(m,1/4)\), the extrema for this cover are
\[
 W_{\min}=m+8\mathbb E[(Y-k)_+],\qquad
 W_{\max}=m+I-8\mathbb E[(Y-k)_+].
\]
The correction is exponentially small: \(\mathbb E[(Y-k)_+]\le m\,\mathbb E[3^Y]/3^k=m(\sqrt3/2)^m\). Moreover, each exterior–exterior edge has at least \(k\) common equal pairs; putting their signed halfspace first adds both endpoints together. Thus **each such edge can individually avoid the slack, but no order avoids aggregate normalized slack of at least \(m-I\)**.

Large rank is intrinsic here, not just a poor choice of representation. Put \(h=m/2\), restrict \(a=(t_1,-t_1,\ldots,t_h,-t_h)\), and let \(b^{(j)}\) be all ones except for \(-1\) at position \(2j\). Then \(a\cdot b^{(j)}=2t_j\), so all labelings of these \(h\) points occur. In any rank-\(r\) ball representation, their threshold values at fixed \(a\) have form \(\|v_j\|^2+2w_a\cdot v_j+c_a\), where \(v_j\in\mathbb R^r\) is the image contribution of \(b^{(j)}\). If \(h>r+1\), take a nonzero dependence \(\sum_j\alpha_j(v_j,1)=0\). The weighted sum of threshold values is then independent of \(a\). But \(\alpha\) has both signs, and labeling according to its signs or their opposites forces that sum strictly positive or strictly negative, respectively. Hence \(r\ge m/2-1\).

The rank estimate therefore cannot yield the desired quadratic bound by switching every function to a low-rank representation. The ordering test also rules out bounding the raw score by \(O(\sqrt n)\) merely by choosing tangents in a better order. What remains missing is a general estimate of **score minus slack** for high-rank balls.
