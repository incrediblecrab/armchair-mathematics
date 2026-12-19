REPORT:

**No counterexample: \(s_W(P,17/6)=L_S(P,17/6)=956/971\).** The three-site cutoff leads to a genuine loss of \(15/971\) from score \(1\), but no dictionary gap. A five-site dictionary design attains the value, and an exact upper certificate on the whole pentagon rules out all 150 two-fixed-vertex, two-sliding-side choices simultaneously.

**Attaining design.** Label the vertices \(A,D,C,B,G\) in cyclic order as \((-5/4,3/4),(-1,-1),(0,-4/3),(5/4,3/4),(1,1)\). Use \(A,D,C\) together with \(T=(68/55,8/11)\), the load tangency on \(CB\), and \(Y=(0,8/9)\), the axis crossing on \(GA\). In order \(A,D,C,T,Y\), the masses are
\[
p=\frac{(103360,1700,116451,105875,2754)}{330140}.
\]
The only positive conductances, in order \(AD,AC,DC,CT,CY\), are
\[
\left(\frac{19}{1942},\frac{3021}{9710},\frac{59}{7768},
      \frac{21175}{66028},\frac{459}{48550}\right).
\]
Exact substitution gives zero residual in both components of (2.1) at every site and \(E[u^2]=E[v^2]=956/971\).

**Upper certificate.** Put \(L=956/971\), \(\alpha=1315/7768\), and
\[
g(u,v)=\frac{(5u-3v-4)(263u-2151v+1912)}{7768}.
\]
By expansion and \(Eu=Ev=Euv=0\), every design satisfies \(Eg=\alpha E[u^2]+(1-\alpha)E[v^2]-L\). Define the hinge field \(H(x)=\mathbf1_{\{u<0\}}R(x-C)\), where \(R(u,v)=(-v,u)\). Its pair work is zero on each side of the cut. For \(u_x<0\le u_y\), its pair work is \(u_y(v_x+4/3)-u_x(v_y+4/3)\ge0\), since \(C\) is the lowest vertex. Thus (2.1) gives \(E[\Lambda x\cdot H(x)]\ge0\).

It remains to check \(f=g+(900/971)\Lambda x\cdot H(x)\le0\). On the right polygon \(CBGY\), the first factor of \(g\) is nonpositive, and the second has vertex values \(4780,1255/2,24,0\), respectively. On the left polygon \(ADCY\), \(f\) is a quadratic vanishing at all four vertices, with positive-definite Hessian
\[
\begin{pmatrix}1315/3884&207/971\\207/971&6453/3884\end{pmatrix},
\qquad \det=\frac{7800111}{15085456}>0.
\]
Convexity gives \(f\le0\) there as well. Hence \(Eg\le Ef\le0\), proving the unrestricted upper bound. This rules out the proposed hypothesis for this polygon and rate; it does not settle \(\Sigma\) for other polygons.
