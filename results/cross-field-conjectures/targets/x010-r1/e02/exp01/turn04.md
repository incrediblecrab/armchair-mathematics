REPORT:

**The split-hub hypothesis gives no counterexample at any rate.** On the entire proposed slice, \(L_S(P,\rho)=s_W(P,\rho)=1-1/\rho\). At \(\rho=2\) the common value is \(1/2\). Five dictionary sites suffice for every \(\rho>1\): the four vertices and the lower side’s vertical-axis crossing. Neither leaf root is needed.

Here is an exact certificate. Put \(c=1-1/\rho\) and use raw coordinates \((u,w)\), with physical map \(T(u,w)=(u,\sqrt{2/\rho}\,w)\). Write
\[
\ell(u)=(u-3)/4,\qquad h(u)=\rho u/4+3(\rho-1)/4.
\]
Take the three lower sites \((u,\ell(u))\) at \(u=-1,0,1\), followed by the two upper sites \((u,h(u))\) at \(u=-c/3-1/8,-3c/16\). The physical polygon is the convex hull of their images under \(T\).

Set \(F=16-c^2,\ G=72-3c-8c^2,\ D=FG\). In the stated order, the masses are
\[
\left(
\frac{c(747+238c-54c^2-16c^3)}{2D},\
\frac{21c(1-c)}D,\
\frac{c(1515-548c-84c^2+32c^3)}{2D},\
\frac{504c(1-c)}{(6+7c)G},\
\frac{96(1-c)}{(6+7c)F}
\right).
\]
They are strictly positive for \(0<c<1\). Exact substitution gives
\[
(\textstyle\sum p_i,Eu,Ew,E[uw],E[u^2],E[w^2])
=(1,0,0,0,c,\rho c/2).
\]
For every pair set \(J_{ij}=\rho p_i p_j(1+u_i u_j)\). These are nonnegative since \(|u_i|\le1\). By the displayed moments, the horizontal force at site \(i\) is \(\rho p_i u_i(1-c)=p_i u_i\), and the raw vertical force is \(\rho p_i w_i\). Thus (2.1) holds after applying \(T\), and the physical moments are \(A=B=c\).

For the matching upper bound, every design in the polygon has \(Eu=Ew=E[uw]=0\). Expanding the product of its two nonnegative side slacks gives
\[
0\le E[(w-\ell(u))(h(u)-w)]
=\frac{\rho}{16}(9c-A-8B).
\]
Hence \(\min(A,B)\le c\), exactly the value attained by the five-site design. This rules out the proposed slice, not counterexamples on other polygons.
