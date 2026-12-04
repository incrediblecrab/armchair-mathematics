REPORT:

Neither `answer_P` nor `answer_notP` was proved. The split-vertex search found full covers whose **sum of directional shadow fractions** is exactly \(1/2\), but none whose **physical cost divided by \(A_{\min}\)** is below \(1/2\). These are different quantities. I also obtained exclusions for several split families that apply to arbitrary Borel bases and arbitrary repair directions. The results below are mathematical arguments and exact rational computations, not Lean proofs.

**An exact optimum for a restricted set of axes.** Write a triangular bipyramid as the convex hull of an equatorial triangle \(Q\) and two poles. By an affine change of coordinates, take the poles vertically above and below \(O\in\operatorname{int}Q\). For each cylinder put
\[
f_i=\frac{\operatorname{area}(B_i)}{\operatorname{area}(\pi_{u_i}K)}.
\]
These fractions are affine invariant: for a fixed direction, the induced linear map between the old and new projection planes multiplies base and shadow areas by the same factor.

Allow the three equatorial side directions and **every** oblique direction along which both poles project into \(Q\) on the equatorial plane. For this set of axes, the minimum of \(\sum_i f_i\) is exactly \(1/2\), even allowing disconnected Borel bases.

To see the lower bound, write \(R\) for the sum of oblique fractions and \(S\) for the sum of side-parallel fractions. Every horizontal slice is a translate of \(hQ\), with \(h\) increasing linearly from 0 to 1 and then decreasing linearly to 0. The oblique cylinders occupy at most \(R|Q|\) in any slice: their footprints are translates, and the full shadow pulled back along each oblique direction is exactly \(Q\).

Sweep the slice by chords parallel to a side \(e\). At distance \(l\) from that side, in units of its altitude, the chord has length \(|e|(h-l)\). Strips parallel to \(e\) delete a set of \(l\)'s of total length at most \(a\), their summed normalized widths. The other strips delete at most \(|e|b\) from each chord, where \(b\) is the sum of their widths divided by their respective full altitudes: for another side making angle \(\theta\) with \(e\), its altitude is \(|e||\sin\theta|\). The worst deletion of \(a\) levels removes the longest remaining chords. Hence the area left to the oblique cylinders is at least
\[
2|Q|\int_a^h(h-l-b)_+\,dl=|Q|(h-a-b)_+^2
\]
when \(a<h\), and the right side is zero otherwise. Thus \(a+b\ge(h-\sqrt R)_+\). Under uniform height, \(h\) is uniform on \([0,1]\); each side shadow has area equal to its altitude times half the total height. Consequently
\[
S\ge2\int_0^1(h-\sqrt R)_+\,dh=(1-\sqrt R)_+^2,
\qquad R+S\ge\tfrac12.
\]

For attainment, take the pole cylinder with base \(O+(Q-O)/2\), of fraction \(1/4\). For side \(i\), let \(d_i\) be the distance from \(O\) to that side and \(w_i\) its full altitude. When \(h>1/2\), select the strip at signed distances \([d_i/2,h d_i]\) from \(O\) toward that side. This covers the remaining part of the sector from \(O\) to side \(i\). Its directional fraction is \(d_i/(4w_i)\), and \(\sum_i d_i/w_i=1\) by partitioning \(Q\) into the three sectors. This is a full integral cover, not a fractional assignment. Its physical ratio can exceed \(1/2\), since each \(f_i\) is multiplied by \(\operatorname{area}(\pi_{u_i}K)/A_{\min}(K)\).

**Finite searches with additional transverse axes.** For the Radon example with vertices
\[
(0,0,0),\ (12,0,0),\ (0,12,0),\ (1,3,10),\ (1,3,-2),
\]
the 37-axis, 2,224-cell search gave an exact lower bound of \(500833333141/10^{12}>1/2\) on the physical ratio in **every affine image**, for bases formed from those cells. The constraints used 100,240 distinct rows witnessed by rational points of the body. Missing a chamber cannot invalidate this *lower* bound: any full cover must satisfy every witnessed row. Dual weights were rounded and rescaled against exact rational cell areas.

Separately, assigning whole closed tetrahedral tiles to axes and charging the **union** of their projected polygons produced full covers, with projection overlaps counted only once. On the same example a cover had fractions \(1/16,1/48,1/6,1/4\), but physical ratio approximately \(0.618466\) in the metric \(G=I+\mathbf1\mathbf1^\top\). Refining the bases or changing the axes is not excluded by the finite-cell calculation.

**Unrestricted exclusions for symmetric and asymmetric splits.** In that metric let
\[
K_e(s,t)=\operatorname{conv}\{s e,-t e,e_1,e_2,e_3\}.
\]
The following are exact lower bounds on total physical cost divided by \(A_{\min}\), with **no restriction on the cover**. The second column is for \(K_e(t,t)\) throughout the indicated interval. The last column holds for every \(s\ge s_0,\ t\ge t_0\).

| \(e\) | Symmetric interval and ratio lower bound | \((s_0,t_0)\) | Ratio lower bound on the orthant |
|---|---|---|---:|
| \((1,-1,1)\) | \([1/16,1/6]\): \(629159/1250000\) | \((1/6,1/4)\) | \(12565631/25000000\) |
| \((2,-1,0)\) | \([3/64,1/6]\): \(25165123/50000000\) | \((1/12,1/8)\) | \(25197723/50000000\) |
| \((2,-1,1)\) | \([1/24,1/6]\): \(50199383/10^8\) | \((1/8,1/6)\) | \(50728393/10^8\) |
| \((1,-2,2)\) | \([1/32,1/6]\): \(50520383/10^8\) | \((1/8,1/8)\) | \(5248401/10^7\) |

The certificate is a mass supported on the body. In physical coordinates, restrict the density
\[
\frac{\mathbf1_{\{|p-c|<r\}}}{\pi\sqrt{r^2-|p-c|^2}}
\]
to \(K\). Every line integral is at most one: on a chord of half-length \(a>0\) the integral is \(\int_{-a}^a(\pi\sqrt{a^2-x^2})^{-1}dx=1\). Fubini therefore bounds the mass covered by any cylinder by its base area.

To certify the mass, start with the whole ball and subtract its facet violations. A single violation or a pair of violations is measured by planar disk area, by projecting onto a plane containing the relevant normals and integrating complete chords. Subtract upper bounds for the singles and add lower bounds for pair intersections on a forest. This is valid pointwise: among \(k>0\) violated facets, at most \(k-1\) forest edges have both endpoints violated.

The computation bounded disk areas by rational polygon clipping. The inner polygon used the four quarter rotations of
\[
\left(\frac{1-w^2}{1+w^2},\frac{2w}{1+w^2}\right),\qquad
w=0,\tfrac1{32},\ldots,\tfrac{31}{32}.
\]
Scaling by \(1+1/1024\) gave the outer polygon; every outer edge was checked to be at distance at least one from the origin. Singles were clipped outward and pairs inward, with square-root bounds rounded in the conservative direction. Numerical optimization chose centers and radii but did not certify any inequality.

For the bounded intervals the mass was computed at each left endpoint on a \(1/192\) grid and compared with the minimum shadow at the right endpoint. Both inclusions go in the needed direction. Minimum shadow was computed on facet-normal cross-product rays: brightness is linear on each normal-arrangement cone, and the triangle inequality shows its ratio to direction length cannot be smaller there than on all generating rays. For the unbounded orthants, the shadow along \(e\) is fixed, because both moving endpoints project to the same point. For example, at \(e=(1,-2,2)\), \(s=t=1/8\), the certified mass is at least \(3111919/6250000\), while that fixed shadow has squared area \(9/10\). The same comparison works for any larger body inside the fixed projection prism that contains this witness body. In the first row the remaining symmetric interval \([1/6,1/4]\) is bridged by mass at least \(46732331/10^8\) at its left endpoint against squared minimum shadow \(25/36\) at its right.

**Small splits of flat sharp seeds also resisted arbitrary repairs.** In physical coordinates
\[
(X,Y,t)=(b(2x+t-1),b(2y-t),y+z),\qquad b\ge1,
\]
split \(0\) into two points in \([-1/40,1/40]^3\) whose segment contains \(0\), keeping \(e_1,e_2,e_3\). Write \(D_y,D_z\) for the depths of the negative coordinate excursions and \(S=D_y+D_z\). The ball kernel centered at \((0,0,1/2)\) of radius \(b/2\) gives the bound
\[
\text{total cost}-A_{\min}/2\ \ge\ \frac{8876}{596625}\,bS .
\]
Here the old seed contributes exactly \(b/2\): on each slice the disk spans the narrower side of the seed rectangle and fits inside the broader side, giving slice mass \(2b\min(t,1-t)\).

For the gain, a split point \(v\) with \(v_y=-D_y<0\) supplies the tetrahedron \(\operatorname{conv}(v,0,e_1,e_3)\). Set \(y=-wD_y\), \(h=v_y+v_z\). Its remaining inequalities are \(wh\le t\) and \(wv_x\le x\le1-t-w(1-h-v_x)\). On \(1/50\le t\le23/50\), use \(0\le w\le W=3/4\). With \(d=1/40\), the disk chord has \(X/b=q_w\cos\theta\), where
\[
q_w^2=Q-4wD_y(t+wD_y),\qquad Q=\tfrac14-(t-\tfrac12)^2/b^2-t^2.
\]
One has \(Q\ge t-2t^2>4Wd(t+Wd)\) on the interval, by checking endpoints of the concave difference. Put \(q=\sqrt Q\), \(q_-=\sqrt{Q-4Wd(t+Wd)}\). The lower \(x\) cut does not bind since \(t+q\le1/\sqrt2<1-2d\). Bound \(q_w\cos\theta\) above by \(B=q\cos\theta\) for positive cosines and \(B=q_-\cos\theta\) otherwise. Then every \(w\) up to \((1-t-B)/(2(1+3d))\) satisfies the upper cut; this endpoint lies in \([0,W]\). The angular mean of \(B\) is \((q-q_-)/\pi<19/300\). Integrating the mass element \(2bD_y\,dw\,dt\,d\theta/\pi\) gives gain at least \(4598bD_y/16125\). The reflected \(z\)-wing gives the same bound and is disjoint at positive \(t\).

Finally project along \((1,rD_y,rD_z)\), \(r=(1-3d)^{-1}\). Both split points project into the triangle of the three unsplit vertices: one side inequality is \(rD_y+(1+rD_z)v_y-rD_y(v_x+v_z)\ge D_y(r-1-3rd)=0\), the second interchanges \(y,z\), and the coordinate sum is at most \(2d(1+rd)\le1\). The resulting shadow has area at most \(b(1+rS)/(1+rS/2)\le b(1+rS/2)\). Subtracting half this bound from the mass gives the stated margin.

The split construction is therefore ruled out on the unrestricted families above, not just for connected repair bases. The unresolved case is a split outside those exclusions with transverse axes whose full oblique footprints exceed the equatorial triangle. There the sweep no longer bounds cost by the same shadow fractions, and the finite meshes do not control arbitrary refinements. No exact strict integral gap, and hence no Lean certificate settling \(P\), was obtained.
