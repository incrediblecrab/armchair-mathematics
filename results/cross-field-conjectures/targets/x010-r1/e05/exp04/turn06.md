REPORT:

**No counterexample from this nesting test.** For every \(0<t\le 1/4\), the new dictionary strictly dominates both specified \(t=0\) moment pairs. Explicit dictionary designs gain more than \(t/4\) in **each** coordinate. In fact, every moment pair attainable on the old dictionary is weakly dominated on the new one. This does not settle \(\Sigma\) for the quadrilateral family or for polygons generally.

**Old designs.** Write \(T_1,T_2\) for the two targets in the order given. Set
\[
H=(-6,0),\quad G=(0,-3),\quad Z=(72/35,3/7),\quad
Y=(-48/7,7),\quad L=(-48/7,2).
\]
Use site order \((H,G,W,Z)\) and cable order \((HG,HW,GZ)\). All unlisted conductances are zero.

| Target | \(W\) | Masses | Conductances |
|---|---|---|---|
| \(T_1\) | \(Y\) | \((1104,637,63,3430)/5234\) | \((1176,504,3430)/5234\) |
| \(T_2\) | \(L\) | \((264,182,63,980)/1489\) | \((336,504,980)/1489\) |

Substitution in (2.1) gives the stated targets exactly. Reset interpolation \(J'_{ij}=\theta J_{ij}+(1-\theta)p_ip_j\), with \(\theta=(\rho_t-1)/7\), transports both without changing their moments; at \(t=1/8\), \(\theta=13/14\).

**New dictionary witnesses.** Put \(r=8-4t\) and use
\[
\begin{aligned}
H&=(-6+3t/11,-7t/11), &G&=(-3t/13,-3-5t/13),\\
Z&=\left(\frac{9r}{5(r-1)},\frac3{r-1}\right),&
L&=\left(-\frac{6r}{r-1},\frac{14}{r-1}\right),&
Y&=\left(\frac{7rH_u}{7(r-1)+H_v},7\right).
\end{aligned}
\]
Here \(H,G\) are vertices, \(K_H(L)=K_H(Y)=K_G(Z)=0\), and all three roots stay on their respective sides throughout the interval.

To rebuild either tree \(D_W\), set \(J_{HG}=1\) before normalization. Solve the two vector equations
\[
p_H H+p_W W=\Lambda^{-1}(H-G),\qquad
p_G G+p_Z Z=\Lambda^{-1}(G-H).
\]
For each leaf \(x\) with hub \(h\), set \(J_{hx}=r p_xv_x/(v_x-v_h)\), then divide all masses and cables by the total mass. Both trees have strictly positive masses and cables and satisfy (2.1) identically.

| Old target | New dictionary design | Exact \((A,B)\) at \(t=1/8\) |
|---|---|---|
| \(T_1\) | \((1-2t)D_Y+2tD_L\) | \(\left(2315406110031/210674122672,\;716237781/368956432\right)\) |
| \(T_2\) | \(D_L\) | \(\left(67851/6058,\;9429/6058\right)\) |

The mixture matters: **\(D_Y\) alone loses horizontal variance** relative to \(T_1\) throughout the interval. To certify the compensation, I formed each coordinate gain divided by \(t\), canceled it as a rational function, and expanded numerator and denominator at a common Bernstein degree on \([0,1/4]\). In table order the degrees were \(7,5,2,2\). Every denominator coefficient was positive, and every corresponding numerator-to-denominator coefficient ratio exceeded \(1/4\). Thus the strict gains hold between samples as well as at them.

**Root transitions and scope.** Exact discriminant, endpoint, and pairwise resultant checks found the only dictionary collision or side-entry event on \([0,1/4]\) at \(t=0\): the dictionary has 12 distinct sites there and 16 for every \(0<t\le1/4\). Exact dual checks on the 12 old sites gave the two upper frontier edges through \((0,21),T_1,T_2\), with normals \((73255/41724,1)\) and \((179815/97344,1)\), and the terminal bound \(A\le T_{2,A}\). The vertical axis pair still attains \((0,21)\) for every \(t\). Convex mixing therefore gives domination of the **entire old dictionary frontier**, without assuming any reported unrestricted bound.
