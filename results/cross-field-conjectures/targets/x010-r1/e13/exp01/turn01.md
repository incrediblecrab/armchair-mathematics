REPORT:

**The hypothesis holds.** For every triangle inward-pointing at the prescribed rate, each Pareto vertex of the moment relaxation is attained on at most four dictionary sites. Mixing adjacent vertices then gives \(L_S(P,\rho)=s_W(P,\rho)=R(P)\). This excludes all such triangles as counterexamples; it does not settle Σ for other polygons. Inwardness here means \(n_E\cdot\Lambda x\ge0\) at both endpoints of every side \(E\), with tangency allowed.

**Exact test instance.** Take \(h=(1,1)\), \(a=(-2,1)\), \(b=(1,-2)\), and \(\rho=8/5\). On \(x(s)=a+s(b-a)\), the decomposition in the hypothesis gives
\[
\kappa(s)=\frac{2+9s}{15},\qquad q(s)=-\frac{(9s-4)(s-2)}{15}.
\]
Thus \(z=x(4/9)=(-2/3,-1/3)\) is a dictionary leaf root. On \((h,a,b,z)\), take masses \((20,5,8,27)/60\) and conductances
\[
(J_{ha},J_{hb},J_{hz},J_{ab})=(5,44,81,20)/450
\]
with all others zero. Substitution in (2.1) gives zero residual at all four sites and \(A=B=1\). The matching upper certificate is
\[
1-A=E[(1+u+v)(1-u)]\ge0,\qquad
1-B=E[(1+u+v)(1-v)]\ge0.
\]
Both products are nonnegative throughout the triangle. In particular, the construction uses both an interior leaf root and a positive cable along its side.

**General exact calculation.** Write the barycentric coordinate vector as \(\ell=c+du+ev\). Every relaxed moment pair lies in the outer polygon defined by \(A,B\ge0\) and the three off-diagonal inequalities of
\[
G=cc^\top+A dd^\top+B ee^\top\ge0\quad\text{entrywise}.
\]
Here \(G\succeq0\) automatically and \(G\mathbf1=c\), so its diagonal is bounded by \(c\) and the polygon is bounded. At a vertex with \(A,B>0\), two independent off-diagonal inequalities are tight. Relabel so \(G_{ij}=G_{ik}=0\), and use vertex \(i\) as apex \(h\). Put mass \(c_i\) there. On the opposite side \(x(s)=v_j+sD\), \(D=v_k-v_j\), the required mass \(w\), conditional mean \(m\), and conditional second moment \(t\) are
\[
w=c_j+c_k,\qquad m=\frac{c_k}{w},\qquad t=\frac{G_{kk}}w.
\]
Indeed,
\[
m-t=\frac{G_{jk}}w\ge0,\qquad
t-m^2=\frac{G_{jj}G_{kk}-G_{jk}^2}{w^2}\ge0.
\]
Thus a side law exists: mix the atom at \(m\) with the endpoint law of mean \(m\). Its barycentric second-moment matrix, including the apex, is exactly \(G\), so it has the prescribed centering and covariance.

The key is to **replace this side law before assigning cables**. Write \(\Lambda x=\kappa(s)(x-h)+q(s)D\). Inwardness on the base gives \(\kappa\ge0\); the tangent cones at its endpoints give \(q(0)\le0\le q(1)\). Moreover,
\[
q(s)=\frac{K_h(x(s))}{\det(v_j-h,D)},\qquad
E[K_h(x)]=(\rho-1)E[uv]+h_vE[u]-\rho h_uE[v]=0.
\]
The apex contributes zero, so \(E_{\rm side}q=0\). For nonzero \(q=q_0+q_1s+q_2s^2\), the target \((m,t)\) therefore lies on the line \(q_0+q_1m+q_2t=0\) inside \(m^2\le t\le m\). Each endpoint of this slice lies either on \(t=m^2\), giving a single **leaf-root atom**, or on \(t=m\), giving a law on the **two side vertices**. Mixing the slice endpoints recovers both target moments using only dictionary sites.

With the resulting unconditional masses, set
\[
J_{xh}=p_x\kappa(s),\qquad J_{v_jv_k}=-p_{v_j}q(0)=p_{v_k}q(1)\ge0.
\]
The equality follows from \(E_{\rm side}q=0\), since every interior atom is a root. These cables balance each side site separately; centering then balances the apex.

**Degeneracies.** If \(q\equiv0\), the quadratic coefficient of \(K_h(x(s))\) gives \((\rho-1)D_uD_v=0\). A vertical base \(u=a\) would force \(h_u=(1-1/\rho)a\), putting the entire triangle strictly on one side of \(u=0\). A horizontal base \(v=b\) forces \(h=(0,(1-\rho)b)\). Centering then puts \(x(m)\) at the base’s axis crossing. Mixing that dictionary atom with the endpoint law of mean \(m\) realizes every required \(t\), with apex cables alone.

Finally, on the \(B=0\) axis let the horizontal chord be \([a,b]\), \(a<0<b\). The two barycentric factors vanishing at opposite chord ends give \(A\le-ab\), and the centered endpoint pair attains equality with \(J=p_a p_b\). The vertical intercept is identical with \(J=\rho p_a p_b\). Thus no Pareto vertex or edge is lost, including at a zero inwardness margin.
