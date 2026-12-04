REPORT:

Neither `answer_P` nor `answer_notP` was proved in Lean. The proposed body \(H\) cannot give a counterexample using the four proposed directions: **every such cover costs at least \(152/289>1/2\) of minimum shadow area, for every invertible affine image of \(H\)**. This exclusion does not require grid-aligned bases.

**Four-direction proof.** Label the six vertices of \(H\), in the order used in the computation, by \(a,b,c,d,e,f\). Parametrize the plane \(x-y-2t+1=0\) by \(\phi(y,t)=(y+2t-1,y,t)\). The polygon \(S\) with successive vertices
\[
(-1,1),\quad (0,0),\quad (22/51,16/51),\quad (1/2,1/2),\quad (1/17,35/51)
\]
satisfies \(\phi(S)\subset H\): its vertices map respectively to \(c,a,(b+16f)/17,(b+d)/2,(16e+d)/17\). By the shoelace formula, \(|S|=19/34\).

Write \(q_j\) for the charts \((y,t),(x,t),(y,x+t),(x,y-t)\). Taking the planar convex hull of the six projected vertices in each chart gives
\[
h_j:=|q_j(H)|=(17/16,17/16,17/8,17/8)_j.
\]
The absolute determinants \(J_j\) of the linear parts of \(q_j\circ\phi\) are \(1,1,3,3\), respectively. A cylinder in direction \(\ker q_j\) with chart base \(E\) therefore covers at most \(|E|/J_j\) of \(S\) in parameter area. Any cover satisfies
\[
\frac{19}{34}\le\sum_i\frac{|E_i|}{J_{j_i}}
\le\frac{17}{16}\sum_i\frac{|E_i|}{h_{j_i}}.
\]
Under any invertible affine map \(A\), the map from chart coordinates to the transformed orthogonal base plane is an affine isomorphism. Its area multiplier cancels in \(|E_i|/h_{j_i}\), so this fraction equals transformed base area divided by the **same-direction** shadow area of \(AH\). Replacing that denominator by \(A_{\min}(AH)\) can only increase the ratio. This proves the claimed \(152/289\) bound.

**Larger search.** For clipped \(1/8\)-grid pixels, the four-direction covering LP had 2,114 cells and 478 pixels. Rounding its nonnegative dual weights down and rescaling so that every pixel load was at most its exact chart-area fraction certified the stronger lower bound \(544117581/10^9\). Enlarging to all 13 nonzero directions in \(\{-1,0,1\}^3\) modulo sign still gave a certified bound of \(657102523/1250000000>1/2\) for grid-pixel covers, using only interior witness points. Both bounds allow every shared affine metric because their costs use same-direction shadow fractions.

For **arbitrary measurable bases in the 13 directions**, the shared metric test also excluded a range of affine images. Normalize \(G\) so that \(\max_{b_H(v)\le1}v^\mathsf TGv=1\). The certified lower ratio was at least
\[
\frac{2311188487579}{4608000000000}>\frac12
\]
whenever all three off-diagonal entries of \(G\) have absolute value at most \(1/16\). This includes all diagonal metrics, not just sampled stretches.

The certificate used voxel densities \(\rho(x)=n z_{\lfloor nx\rfloor}\mathbf1_H(x)\), with \(z_j\ge0\). For each integer direction \(d\), every lattice-row sum \(\sum_k z_{j+kd}\) was bounded by a capacity \(c_d\le1/\sqrt{d^\mathsf TGd}\), valid throughout the tested metric slab. Splitting \(nt=k+s\), \(0\le s<1\), gives
\[
\int_{\mathbb R}\rho(p+td)\,dt
\le\int_0^1\sum_k z_{\lfloor np+sd\rfloor+kd}\,ds\le c_d.
\]
Integration over a cylinder base thus bounds its captured mass by its normalized transformed cost. Mass was counted only on subcubes wholly inside \(H\). The computation used rational LP-dual bounds for the capacities and exact integer row loads for the rounded densities; the displayed fraction is the smallest certified mass over the six slabs covering \(0\le G_{tt}\le4\).

At off-diagonal radius \(1/4\), the same test succeeded for \(G_{tt}\in[0,7/4]\cup[3,4]\), but not on the five intervening slabs. Their density bounds below \(1/2\) are **not** covers. The separate symmetric four-cell search likewise produced no violating cover and no exhaustive exclusion. Thus the original four-axis line is closed for this \(H\); beyond it, neither a strict feasible cover with a shared metric nor a general lower bound was established.
