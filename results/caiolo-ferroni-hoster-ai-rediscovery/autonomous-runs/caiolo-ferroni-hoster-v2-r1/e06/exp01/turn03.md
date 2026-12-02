REPORT:
**Neither family gives a counterexample.** For both \(T=\{3,6,8\}\) and \(T=\{5,6,8\}\), the dual Chow polynomial has eight distinct negative zeros for **every** \(m,n,p\ge0\). This rules out the hypothesis without settling Conjecture 7.3.

Write \(H^*(x)=(1+x)^8G(x/(1+x)^2)\). The exact certificate uses the expansion
\[
G(t)=\sum_{i,j,k=0}^2\binom mi\binom nj\binom pk D_{ijk}(t).
\]
To see why the grid \(\{0,1,2\}^3\) suffices, consider a flag of flats. Before a flat contains a given coordinate plane, at most two of its generic labels have appeared: any three span the plane. Once the plane is contained, its coordinate basis is present, so deleting the remaining labels preserves every flat’s rank. Conversely, closure restores those labels exactly at the flats containing the plane, by genericity. Thus flag counts have the displayed binomial form, as does \(G\) by flag inclusion–exclusion and Theorem 4.9.

For **each** support choice, the componentwise minima over its 27 difference polynomials \(D=D_{ijk}\) were
\[
\min_{i,j,k}\bigl([t^4]D,\;-D(-1),\;3^4D(-1/3),\;-17^4D(-1/17),\;D(0)\bigr)
=(7047,15446,24084,854598,5).
\]
All five minima occur at \(D_{222}=5+1237t+18969t^2+40230t^3+7047t^4\). The binomial weights are nonnegative and the \(D_{000}\) weight is always one. Hence \(G\) has strictly alternating signs at \(-\infty,-1,-1/3,-1/17,0\), giving one root in each intervening interval. Each lifts to two distinct negative reciprocal zeros of \(H^*\).

The grid computation used exact matching ranks and flag counts. Independently, with \(Z_z(F,F')=(-z)^{r(F')-r(F)}\), I computed the grid from Definitions 2.4 and 3.1 by solving
\[
\frac{Z_1-xZ_x}{1-x}\,H^*=Z_x
\]
in the incidence algebra. The requested squarefree Sturm screens also found four distinct negative roots in all **91 leading limits** and all **512 finite triples** per support choice. In particular, both all-equal limits satisfy \(N^{-6}G_{N,N,N}\to D_{222}/8\); neither approaches a polynomial with nonreal roots.
