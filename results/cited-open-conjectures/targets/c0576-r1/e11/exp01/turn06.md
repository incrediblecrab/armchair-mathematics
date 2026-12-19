REPORT:

**No counterexample exists in the proposed family.** On \(AG(3,2)\), every integral big and nef divisor invariant under a fixed two-dimensional translation subgroup \(U\) has \(P=-\chi_M([L_D^{-1}])\ge0\). The largest height exhausted by enumeration was **\(a=12\)**, with no partially searched height. An exact polynomial certificate covers every \(a\ge13\). This excludes the family, not the general conjecture.

**Finite search.** Symbolic expansion over the actual 28 lines and 14 planes gave residuals exactly \((0,0)\) for the proposed \(P\)- and \(V\)-difference identities. I enumerated ordered **integral endpoints**, so half-integral midpoints were included. After the line, point-square and parallel-packing cuts, the labeled counts with \(P<0\), in order from \(a=1\) through \(12\), were
\[
0,\ 0,\ 16,\ 40,\ 52,\ 102,\ 120,\ 204,\ 230,\ 356,\ 392,\ 568.
\]
All **2,080** had a plane parallel to \(U\) of height \(a\) and had **\(V=0\)**. Thus none reached the full interval or independent ring-certificate stage.

**Unbounded certificate.** Label the cosets \(0,1\), with plane heights \(h,g\). First suppose \(h,g\le a-3\). Distribute masses \(m=\max(3,h)\) and \(a-m\) uniformly over the two cosets, writing \(\mu(F)\) for the mass of a flat. For a representative point \(p_i\) of each coset put \(B_i=Q_{p_i}^2-\sum_{H\ni p_i}t_H^2\), using the point cut in the log. Put \(A_H=c_H^2-\sum_{L\subset H}b_L^2\). Direct symbolic expansion gave
\[
\begin{aligned}
18P={}&5a-18+3(m-3)B_0+3(a-m-3)B_1\\
&+2\sum_{i=0}^1\sum_{L\ni p_i}(b_L+\delta_L)
+6\sum_L(\mu(L)-b_L)b_L\delta_L
+3\sum_H(\mu(H)-c_H)A_H .
\end{aligned}
\]
Every remainder is nonnegative. Parallel packing gives \(\mu(L)\ge b_L\) and \(\mu(H)\ge c_H\). For \(A_H\ge0\), nef interval weights \(w\) on \(H\) satisfy \(w(H)=c_H,\ w(L)\ge b_L\), while \([p,H]\) gives \(\sum_{p\in L\subset H}b_L\le c_H\). Hence \(\sum_{L\subset H}b_L^2\le\sum_{L\subset H}b_Lw(L)\le c_H^2\). In particular, **\(18P\ge5a-18>0\)** in this case.

It remains to take \(h=\max(h,g)=a-d\) with \(d=0,1,2\). Index the six transverse plane directions by edges of the four exterior line directions. Opposite edges have the same inner direction \(i\). Write their heights as \(z_i+k_e\), where \(z_i\) is the corresponding tall-coset line height. The point and line cuts give \(k_e\ge o_j+o_l\) for edge \(e=jl\) of exterior line heights \(o_j,o_l\), and \(k_e+k_f\le d\) for opposite edges. This leaves exactly **1, 31, 334** labeled residual patterns for the three gaps.

Substitution gives **\(V=0\)** for gap zero and **\(P=0\)** for gap one. For gap two, write \(h=2t+\epsilon\), mark direction \(i\) by \(n_i=1\) if either residual is two, and let \(I\) indicate an exterior line height of two. All 334 patterns give
\[
P=\binom h2-\sum_i z_i(z_i-1+2n_i)+4I(1-h+\textstyle\sum_i z_i).
\]
Here \(0\le z_i\le t-n_i\) and \(\sum_i z_i\le h\). This polynomial is concave in \(z\), so its minimum over that clipped box occurs at a vertex. The exact vertex bounds for \(I=0,1\), respectively, were \(t-6,t-4\) for even \(h\), and \(3t-12,3t-8\) for odd \(h\). At \(a\ge13\) one has \(t\ge6\) and \(t\ge5\), respectively, so none is negative. Thus breaking translation symmetry in precisely the proposed way cannot reverse the sign.
