REPORT:

No counterexample. **Every finite set with \(xy\)-shadow exactly \(A_1\) and one or two points above the apex has an odd plane direction**, with no restriction on the other finite real height fibers. The exact search found no doubleton survivors through normalized integer apex width \(120\); the symbolic calculation removes the width bound. This excludes the proposed family, not a counterexample to Question 1.1 elsewhere.

**Exact parity reduction.** Assume an all-even lift. Then \(N=|S|\) is even, and in every line direction the loss \(N-n_S\) is even, by Proposition 2.2. Use height masks over \(\mathbb F_2\), with \(A\) the reflected lower layer, \(M,B\) the actual middle and upper layers, \(D\) the apex mask, and \(C=M_{-1}\). Write \(H=AM+BM^*\) for the adjacent-layer pair parities. Enumerating the shadow lines gives
\[
H_s^2=D M_{-1-2s}^*
\quad(s=-6,5,-3,2,-4,3),\qquad
H_{-1}(Z^3)=D L_2^*.
\]
At each of the six boundary slopes the only nonadjacent shadow pair joins the middle to the apex. At \(-1\) it joins lower \(x=2\) to the apex, with no intermediate point. Thus \(Z^3\) is **dilation**, not a polynomial cube.

The factorization works for unrestricted real heights. The only half-integral shadow slopes are \(-7/2,-1/2,5/2\), all exclusively lower-to-upper, so \(AB\) has only even \(X\)-degrees. Halving the finitely generated height lattice makes it a square without imposing any height-parity assumption. Also \(H\) is confined to \(X\)-columns \([-6,5]\), so in
\[
(AA^*+BB^*)M=A^*H+BH^*
\]
the right side has width at most \(20\), whereas \(M\) has width \(22\). Hence \(AA^*=BB^*\). Removing the gcd in the Laurent polynomial ring gives, with \(Y=X^3\),
\[
A=X^{-5}TU^2,\quad B=X^{-5}TV^2,\quad
V=gY^rU^*,\quad r\in\{0,1\},
\]
where \(U,V\) are coprime, \(g\) is a height monomial, and \(\deg_Y T=3-2r\). Write \(t_i=[Y^i]T\) and \(K=U^2M+V^2M^*\).

**The two isolated columns.** In both branches the coefficient calculation gives
\[
H_0=L_{-1}^*C,\qquad H_{-1}=B_{-2}C^*.
\]
For \(r=0\), the only possible columns of \(K\) are \(K_{-1}=U^2C\) and \(K_1=V^2C^*\). For \(r=1\), write \(U=a+bY,\ V=c+eY\), so \(c=gb^*\). With \(P=K_{-1}\), the four values \(H_{-6},H_5,H_{-3},H_2\) are respectively
\[
t_0P,\quad t_1g^2P^*,\quad t_1P,\quad t_0g^2P^*.
\]
Substitution into the boundary equations gives
\[
(M_5,M_{-5}^*)=g^4(P^*/P)^2(M_{-11},M_{11}^*).
\]
Thus \(K_{-11}=a^2M_{-11}+c^2M_{11}^*=0\) cancels the nuisance terms in \(K_5\), and reflection cancels those in \(K_1\). This leaves \(K_5=b^2C,\ K_1=c^2C^*\), proving the two column identities and also giving \(H_3=t_1b^2C\).

At slope zero, \(H_0=L_{-1}^*C\) says the loss **outside** \(x=-1\) is even at every height velocity. Inside that column the consecutive slope sets \(C-L_{-1}\) and \((D-C)/2\) must have identical extrema: a strict outer extreme gives exactly one pair, since every lower-to-apex slope is a weighted average through a middle point. Writing \(w\) for height width gives
\[
w(D)=2w(L_{-1})+w(C).
\]

**Branch \(r=0\).** Here \(K_5=0\) gives \(w(M_5)=w(M_{-5})\), so the boundary equations at \(-3,2\) give \(w(t_1)=w(t_2)\). Consequently \(L_{-1},L_2,B_{-2}\) have the same width \(l\). With \(d=w(D)\) and \(k=w(C)\), the zero and \(-1\) identities give \(d=2l+k\) and \(d+l=3(l+k)\). Hence \(k=0\).

For a doubleton apex, an affine normalization now puts \(C=\{0\}\), \(D=\{0,2h\}\), and \(L_{-1}=-F\), with \(\min F=0,\max F=h>0\). Let \(f\) be the least positive member of \(F\). At velocity \(f/3\) the lower point of height \(-f\) meets the apex point of height zero. No consecutive pair has that slope, and no other lower-to-apex pair has it. The loss is therefore odd. Direct intercept counts also verified this first-gap witness for all **8,191** integer masks with \(1\le h\le13\).

For a singleton apex, \(l=k=0\), so \(U,V\) are monomials. A height translation makes \(B=A\). Then \(H=A(M+M^*)\) confines \(M+M^*\) to columns \([-1,1]\). Since middle \(x=1\) is absent and \(C\) is a singleton, all points pair by negation except \(p=(-1,0,c_0)\) and the apex \(q=(-1,2,e_0)\). The explicit normal
\[
u=(2c_0,c_0-e_0,2)
\]
annihilates both. Its occupied levels consist of zero and opposite nonzero pairs, so \(m_S(u)\) is odd. No second shadow is needed.

**Branch \(r=1\).** Put \((\alpha,\beta,x,y)=(w(a),w(b),w(t_0),w(t_1))\) and \(m=w(M_{-7})\). The extreme-column cancellation and the slope \(0,-1,3\) equations give four exact zero rows:
\[
\alpha+y-\beta-x,\quad
d-2(x+2\beta)-k,\quad
d+y+2\alpha-3(y+2\beta+k),\quad
d+m-2(y+2\beta+k).
\]
Their integer combination with coefficients \((2,-1,-1,2)\) is \(2m\). Thus **\(M_{-7}\) is a monomial**.

Now use the full dilation identity. Specialize the height lattice to integers injectively on the finitely many supports involved, and let \(v\) be order of vanishing at \(Z=1\). Reflection and dilation by \(3\) preserve \(v\) in characteristic two. Since \(H_3=t_1b^2C\) and \(H_{-1}=t_1c^2C^*\) with \(c=gb^*\), they have the same order. The slope \(3\) and \(-1\) identities therefore give
\[
v(D)=2v(H_3),\qquad v(D)+v(L_2)=v(H_{-1})=v(H_3).
\]
A doubleton has \(v(D)>0\), forcing \(v(L_2)=-v(D)/2<0\), impossible. For a singleton, the width rows instead give \(d=2(\alpha+\beta+x)=0\) and \(y=0\). Then \(a,b\) are monomials, making \(gYU^*\) a monomial multiple of \(U=a+bY\), contrary to coprimality. This closes the last branch.
