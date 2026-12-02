REPORT:

**No counterexample exists in the proposed family at either tested rank.** For every prime power \(q\) and every spanning \(S\subseteq\mathrm{AG}(2,q)\), the affine matroid on \(S\times\mathbb F_q^k\) has **four distinct negative dual Chow zeros for \(k=2\)** and **six for \(k=4\)**. This rules out the hypothesis at ranks five and seven, not Conjecture 7.3 in general.

The search tested 1,386 distinct \((q,|S|,L,I)\) tuples at each rank, including every spanning-set histogram for \(q=2,3,4\), grids, modified subplanes, and unions of lines with a conic. Every square-free Sturm computation gave \((\deg,V(-\infty),V(0))=(2,2,0)\) or \((3,3,0)\), respectively. The following exact certificates extend that result to **all** spanning sets and field sizes at these ranks.

**Reconstructing the computation.** Write \(n=|S|\), \(r=k+3\), and \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\). I computed \(G\) by \(WH^*=Z(-x)\) and independently by the flag formula of Theorem 4.9. To reproduce the latter, for each selected rank \(h_i\) sum over nondecreasing projection dimensions \(d_i\in\{0,1,2\}\) and vertical kernel dimensions \(0\le j_i\le k\) satisfying \(1+d_i+j_i=h_i\). The weight of a nonempty sequence is
\[
 {k\brack j_1}_q q^{(k-j_1)(d_1+1)}
 \prod_{i>1}{k-j_{i-1}\brack j_i-j_{i-1}}_q
 q^{(k-j_i)(d_i-d_{i-1})}.
\]
Multiply by \(1,n,L,I\) according as the sequence uses neither projection dimension \(0,1\), only \(0\), only \(1\), or both. This works because a flat over \(B\) is spanned precisely when \(S\cap B\) spans \(B\). The resulting flag counts \(f(T)\), with \(f(\varnothing)=1\), give the four columns of \(G\) by
\[
 G(t)=\sum_{\substack{D\subseteq[r-2]\\D\ \mathrm{stable}}}t^{|D|}
 \sum_{T\subseteq[r-1]\setminus D}(-1)^{r-1-|D|-|T|}f(T).
\]
In both ranks the constant is \((1-n-L+I)\prod_{h=3}^{k+2}(q^h-1)>0\): the point–secant incidence graph is connected and contains a cycle from any noncollinear triple.

**Rank five: the sharp discriminant ratio is \(2\).** Write \(G=A+Bt+Ct^2\). The exact inequality is \(E=qB-2A-q^2C>0\), so \(B^2/(4AC)>2\). For a reproducible sign certificate, write \(E=e_0+ne_n+Le_L+Ie_I\) using the four columns above, and put \(F=e_L+2e_I\). After substituting \(q=z+3\), the minimum coefficients of the following five polynomials, in order, are **\(1,2,2,1,5\)**:
\[
 -e_L,\quad -F,\quad 2e_0+6e_n+6F,\quad
 2e_0+2(q+2)e_n+(q+2)(q+1)F,\quad 2e_n+(q+1)F.
\]
Indeed, \(2L\le I\le n\min(n-1,q+1)\), so \(2E\) is bounded below by \(2e_0+2ne_n+Fn\min(n-1,q+1)\). This is concave from \(n=3\) to \(q+2\), then affine with positive slope; the certificate checks both endpoints and that slope. At \(q=2\) the two possible values of \(E\) are \(138,364\). The bound is sharp: along odd primes \(q\ge5\), take \(S=\{0,\ldots,(q-3)/2\}\times\mathbb F_q\). The leading terms of \((A,B,C)\) are \((q^{10}/2,2q^9,q^8)\), so the ratio tends to \(2\), not the collision threshold \(1\).

**Rank seven: two separators work for every \(S\).** The cubic \(G\) has one root in each interval cut out by
\[
 -\infty,\qquad -q,\qquad \tau=-\frac{3(q-1)^2}{8q},\qquad 0.
\]
Here is the exact sign certificate. Set \((u,v,w)=(1/n,L/n,I/n)\). Then \(0\le u\le1/3\) and \(1\le v,\ 2v\le w\le q+1\). In particular \(L\ge n\): the point-by-secant incidence matrix has row Gram matrix \(\mathbf1\mathbf1^\top+\operatorname{diag}(\deg(p)-1)\), positive definite since every retained point lies on at least two secants.

The normalized polynomial \(P=6G/n\) is affine in \((u,v,w)\), so it suffices to check the six vertices: first \(u=0\), then \(u=1/3\), each with \((v,w)=(1,2),(1,q+1),((q+1)/2,q+1)\). After substituting \(q=z+2\), the minimum integer coefficients are:

| Polynomial checked | Minima at the six vertices, in order |
|---|---|
| \([t^3]P\) | \(6,6,3,6,6,3\) |
| \(P(-q)\) | \(12,6,3,8,2,3\) |
| \(-(8q)^3P(\tau)\) | \(306,258,9,114,66,9\) |

Thus the cubic signs are strictly \(-,+,-,+\) at the four endpoints. In both ranks, each negative root \(t\) of \(G\) lifts to two distinct negative reciprocal roots of \(H^*\), since the equation \(tx^2+(2t-1)x+t=0\) has discriminant \(1-4t>0\), product \(1\), and negative sum.
