REPORT:

The proposed separate-cap construction cannot violate \(P\). Write \(S=s+t\) and \(K=\operatorname{conv}(T,W)\), where \(W\) is the fifth vertex. If each cap gets its own cylinder covering only what the original two cylinders missed, then, for **every** switch level and every choice of the two new axes,
\[
\operatorname{totalArea}\ \ge\ \frac{1+S}{2+S}\,A_{\min}(K).
\]
The factor is strictly greater than \(1/2\) for every \(S>0\). This is a geometric exclusion of the proposed construction, not a Lean proof of either global theorem.

**Exact price bound for the clipped caps.** Let \(p_1,\ldots,p_4\) be the original vertices, \(x_i\) their barycentric coordinates, \(J=6\operatorname{vol}(T)\), \(D=|p_1-p_2|=|p_3-p_4|\), and \(D_*=\operatorname{diam}(K)\). Put \(r=x_1+x_2\). At switch level \(h\in[0,1]\), the original \(12\)-axis cylinder uses the triangle \(x_3,x_4\ge0,\ x_3+x_4\le1-h\); the \(34\)-axis cylinder uses \(x_1,x_2\ge0,\ r\le h\). Their combined cost is
\[
\frac{J}{2D}\big((1-h)^2+h^2\big).
\]

Consider the cap \(H=\operatorname{conv}(p_1,p_2,W,p_4)\), whose determinant is \(sJ\). Use barycentric coordinates \(y_1,y_2,y_W,y_R\) in \(H\), with \(R=p_4\). Then \(x_3=-s y_W\) and \(r=1-y_R+S y_W\). The set to price is the clipped polytope \(G=H\cap\{r\ge h\}\), not all of \(H\). Indeed, the residual lies in \(G\), and for every \(0<\lambda<1\), the entire set \((1-\lambda)G+\lambda W\) is residual: it has \(x_3<0\) and \(r>h\). Thus in every direction the residual costs exactly the shadow area of \(G\), even though some boundary points have already been covered.

Represent an arbitrary axis by \(v=\sum_i d_i p_i'\ne0\), where \(p_i'=(p_1,p_2,W,R)_i\) and \(\sum_i d_i=0\). Put \(q=h^2/(1+S)\). The exact shadow formula is
\[
\frac{4\|v\|}{sJ}\operatorname{area}(\pi_{v/\|v\|}G)
=(1-q)(|d_1|+|d_2|)+(1-h^2)|d_W|+|d_R|+q|d_R-Sd_W|.
\]
To see this, the cut removes the tip at \(R\) at fractions \(h,h,h/(1+S)\) on its three incident edges. The old faces \(1,2,W,R\) therefore retain area fractions \(1-q,1-q,1-h^2,1\), respectively. The new face contributes the last term by oriented face-vector balance. Half the sum of absolute projected face areas is the shadow area.

Subtracting \((1-q)\sum_i|d_i|\) from the right side leaves
\[
q\big(|d_R|+|d_R-Sd_W|-S|d_W|\big)\ge0.
\]
Also \(\|v\|\le D_*\sum_i|d_i|/2\): dividing by the sum of the positive \(d_i\) expresses the resulting vector as a difference of two convex combinations of vertices. Hence this residual cap costs at least \(sJ(1-q)/(2D_*)\). The other costs at least \(tJ(1-q)/(2D_*)\) by interchanging \(3,4\).

Consequently the total cost \(C\) satisfies
\[
\frac{2D_*}{J}C
\ge (1-h)^2+h^2+S(1-q)
=\frac{2+S}{1+S}\left(h-\frac{1+S}{2+S}\right)^2
 +\frac{(1+S)^2}{2+S}.
\]
On the other hand \(A_{\min}(K)\le 3\operatorname{vol}(K)/D_*=J(1+S)/(2D_*)\). For the inequality, project along a diameter. Fiber length is concave on the shadow and equals \(D_*\) at the projected diameter. Its superlevel set at \(uD_*\) thus contains a copy of the shadow scaled by \(1-u\); integrating \((1-u)^2\) gives the volume bound. The volume identity follows by adding \(T\) and the two visible-facet caps, with determinants \(J,sJ,tJ\). This proves the claimed exclusion.

**One-sided slopes, including the new polar vertices.** Measure areas in units of \(J/(2D)\). For a fixed admissible tetrahedron and \(0<a<1\), \(D_*=D\) for all sufficiently small \(S\): the limiting fifth vertex is interior to edge \(12\) and is strictly less than \(D\) from all four vertices. In that regime the cap bounds above are attained *exactly* by taking both cap axes parallel to \(12\), i.e. \(d_W=d_R=0\). The optimal separate-cap cost over all axes and switches is therefore \((1+S)^2/(2+S)\), with slope \(3(s_0+t_0)/4\) at \(\varepsilon=0\).

For comparison, set \(E=p_1-p_2\), \(k_j=\langle E,p_j-p_2\rangle/D^2\), and
\[
\rho_j=\min\left(\frac{k_j}{a},\frac{1-k_j}{1-a}\right),\qquad j=3,4.
\]
The true minimum shadow in the same units is
\[
1+\varepsilon(s_0\rho_3+t_0\rho_4)+O(\varepsilon^2).
\]
Here is the polar calculation. Put \(A=(1+S)a,\ B=(1+S)(1-a)\), and \((s_3,s_4)=(s,t)\). For a velocity \(v=\sum_{i=1}^4 d_i p_i\) in original barycentric coordinates, the six facet forms are
\[
d_1,\quad d_2,\quad A d_j+s_jd_1,\quad B d_j+s_jd_2\quad(j=3,4).
\]
The normalized brightness is \(D/(2\|v\|)\) times the sum of their absolute values. These forms come from the two retained facets and the four facets joining \(W\) to their horizon edges. A minimum occurs on an intersection of two zero forms, since maximizing \(\|v\|\) on the polyhedral unit ball of the numerator attains a maximum at a vertex.

At \(\varepsilon=0\), only the two diameter axes minimize: equality in the tetrahedral diameter bound requires all the positive-to-negative edge displacements used in the convex combination to be the same diameter vector. Near \(34\) the only candidate is still \(d_1=d_2=0\), giving brightness \(1+S\). Near \(12\) there are four candidates, choosing one zero form for each \(j=3,4\). Choosing both forms for the *same* \(j\) instead gives the direction from \(W\) to the opposite remaining vertex, which does not limit to \(12\).

To evaluate the four candidates, scale so that \(d_1=1-a(d_3+d_4)\), and write \(d_j=\varepsilon z_j\), \((\sigma_3,\sigma_4)=(s_0,t_0)\). Expanding the brightness, the linear coefficient is the sum over \(j\) of
\[
(1/2-k_j)z_j+
\frac{|az_j+\sigma_j|+|(1-a)z_j-\sigma_j|}{2}.
\]
The two limiting zero-form choices give \(z_j=-\sigma_j/a\) or \(\sigma_j/(1-a)\), with respective coefficients \(\sigma_j k_j/a\) and \(\sigma_j(1-k_j)/(1-a)\). The choices are independent, yielding the stated slope. Since \(\rho_j\le1\), the half-shadow target grows at most at rate \((s_0+t_0)/2\), strictly slower than the optimal separate-cap cost.

**Merging coincident new axes does not rescue the perturbation.** If the two residual projections are purchased as a single union, the separate-cap sum might overcount their overlap. For \(0<S\le1/100\) that overlap is too small, uniformly in the metric. In the same normalized units, any putative violation has new-base budget at most \(S/2\) and \(h\le 1/2+\sqrt S/2\le0.55\), by the original cost and the diameter upper bound. Scale the common velocity to \(\|v\|=D\). The retained part of the old face \(x_j=0\) alone has projected area \((1-h^2)|d_j|\), so \(|d_3|,|d_4|\le S\). Expanding \(v\) relative to \(p_2\) gives \(1-2S\le|d_1|\le1+2S\).

Use projection coordinates \(x_j-(d_j/d_1)x_1\), \(j=3,4\). The first clipped cap has width at most \(S+(1+S)S/(1-2S)<3S\) in the first coordinate, and the second has the same bound in the second coordinate. The normalized area Jacobian is \(2|d_1|\) by the edge determinant. Thus their overlap costs at most \(19S^2\). But the separate-cap bound exceeds the half-shadow target by at least
\[
\frac{D}{D_*}\frac{S(1+S)}{2(2+S)}
\ \ge\ \frac{S}{2(2+S)}\ >\ 19S^2.
\]
Here \(D_*\le(1+S)D\) since \(W\) is within \(SD\) of its limiting point on edge \(12\).

Thus there is no strict slope advantage to certify on this line. The argument does not cover schemes that redistribute pieces of *each* residual cap among multiple distinct axes. Neither `answer_P` nor `answer_notP` is established.
