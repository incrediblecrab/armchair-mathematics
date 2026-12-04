REPORT:

**The Hahn-path hypothesis is ruled out for all five polygons.** In each, a path on the five polygon vertices gives \(L_S>1/2\). Every commonly dilated Hahn path that fits in the polygon scores strictly below \(1/2\), even beyond the tested range \(3\le n\le24\). This gives no counterexample and does not decide Conjecture \(\Sigma\).

The table gives exact dictionary bounds and the best dilated Hahn path in the tested range. With \(M=1/d\) as listed, its exact score is \((1/2-1/[n(n+1)])/M^2\).

| Interior knots | Vertex-design score \(\le L_S\) | Dual bound \(C\ge L_S\) | Best \(n\) | \(M\) at best \(n\) |
|---|---:|---:|---:|---:|
| \(-1/2,1/4\) | \(1119/1952\) | \(41/64\) | 23 | \((2\sqrt{552}-11)/36\) |
| \(-5/8,1/4\) | \(19449/33472\) | \(177/256\) | 23 | \((136+50\sqrt{552})/1311\) |
| \(-3/8,1/4\) | \(3323/5824\) | \(41/64\) | 24 | \((176+2\sqrt{600})/225\) |
| \(-1/2,1/8\) | \(8211/14272\) | \(177/256\) | 24 | \((26+2\sqrt{600})/75\) |
| \(-1/2,3/8\) | \(29379/51008\) | \(177/256\) | 24 | \((26+2\sqrt{600})/75\) |

**Dictionary certificates.** Order the vertices from \((-1,1)\) to \((1,1)\) along the lower boundary; consecutive knots \(s,t\) give the vertex \(((s+t)/2,\,2st-1)\). Join only consecutive vertices. For the unshifted polygon, the masses and edge conductances, both before division by \(3660\), are respectively
\[
(585,780,720,840,735),\qquad (2340,1872,1680,1960).
\]
They give \((A,B)=(1119/1952,177/244)\). All five rows are reproducible by solving \(\sum_{j\sim i}q_{ij}(x_i-x_j)=\Lambda x_i\) on this same path, then setting \(p_{i+1}/p_i=q_{i,i+1}/q_{i+1,i}\) and \(J_{i,i+1}=p_iq_{i,i+1}\). Positivity and both force balances were checked in rational arithmetic. For the upper bounds, take \(\alpha=1\) and \(U_i=(0,-1/8)\) on the **full dictionary**. Every pair has zero work, and the convex site expression \(u^2-v/2\) is bounded throughout the polygon by its vertex maximum \(C=1/2+\max_{\text{consecutive }s,t}(t-s)^2/4\).

**Why increasing \(n\) cannot help.** The common outer tangent \(4u-v\le3\), tested at the Hahn endpoint \(r=\sqrt{n/(n+1)}\), forces
\[
d^{-1}\ge\frac{4r-(2r^2-1)}3=1-\frac23(1-r)^2.
\]
Since \(1-r=1/[(n+1)(1+r)]\), squaring gives \(d^{-2}>1-2/[n(n+1)]\). Thus the scaled score is strictly below \(1/2\). The undilated path already fits, so the best scaled scores converge to \(1/2\) from below, while every dictionary lower bound in the table stays strictly above it.
