REPORT:

The padded endpoint charges work. Under the logged one-block reductions, the weakest bound occurs at \(d=8\) with a length-two arm, and even there
\[
R-\mathrm{rad}\ \ge\ \frac{41}{10}-\frac{105}{8\sqrt{11}}\ >\ \frac1{10}.
\]
No counterexample emerged. This certifies the level estimate, not the preceding reductions.

**Block edges.** On an edge \(vw\) between levels \(i,k\), both padded degrees \(c_v,c_w\) lie in \([4,\min(M_i,M_k)]\): the block neighbors of either endpoint occupy three consecutive levels within each five-level window. Thus \(\sqrt{c_v/c_w}+\sqrt{c_w/c_v}\) is at most both \(g(M_i)\) and \(g(M_k)\), giving
\[
\frac1{\sqrt{c_vc_w}}\ \ge\ \frac1{c_vg(M_i)}+\frac1{c_wg(M_k)}.
\]
Write \(p_v=1/\sqrt{c_v}\) and \(\delta_v=(p_v-1/\sqrt{d_v})_+\). The actual edge weight is at least \((p_v-\delta_v)(p_w-\delta_w)\), so its loss from padding is at most \((\delta_v+\delta_w)/2\), **including when both ends are armed**. An armed root therefore owes at most \(L(b)=b\delta_v/2\); an unarmed root owes zero. The separate shortfall from \(b/[c_vg(M_i)]\) to \(1/g(M_i)\) is at most \((4-b)_+/8\), zero for every unarmed root by the logged minimum-degree bound.

**Arm balances.** Put \(z=1/\sqrt{b+1}\) and \(t=1/\sqrt2\). The exact arm sums are \(z\) and \(t(1+z)\) for lengths one and two. For \(b=2,3\), \(L=0\): the sums are at least \(1/2\) and \(3t/2\), exceeding the respective maximum bills \(11/40\) and \(7/8\). For every \(b\ge4\),
\[
L(b)=z\,\frac{\sqrt b}{2(\sqrt{b+1}+\sqrt b)}<z/4.
\]
The unit arm retains more than \(3z/4\), positive for all \(b\) and greater than \(1/40\) for \(b=4,5\). The longer arm retains more than \(t+(t-1/4)z>5/8=3/5+1/40\). Consequently, with \(N\) the number of armed roots of block degree at most five,
\[
R\ge \sum_i\frac{s_i}{g(M_i)}+\frac{3e}{5}+\frac N{40}.
\]

**Window accounting.** Use \(s_i/g\ge2u_i\sqrt{s_i}-u_i^2g\), with \(u_i=1/2\) for a singleton and \(t\) otherwise. At \(g=2\) each singleton contributes \(1/2\); every other level contributes \(1+\sqrt2(\sqrt{s_i}-\sqrt2)\). Only the two end levels can be singletons, so the baseline before excesses is at least \(h\).

Insert the level-one excess \(d-2\) first. It affects only levels \(0\) through \(\min(3,h)\), with total coefficient \(\sum u_i^2\le1/4+3/2=7/4\). Its penalty is therefore at most \((7/4)(g(d+3)-2)\).

For an ordinary excess \(x=s_j-2\ge1\), an already active window grows by
\[
g(B+x)-g(B)\le\frac{\sqrt{B+x}-\sqrt B}{2}
\le\frac{\sqrt{2+x}-\sqrt2}{2}.
\]
The same bound pays the **first** activation \(g(5+x)-2\): at \(x=1\), \(g(6)-2=5/\sqrt6-2<1/8<(\sqrt3-\sqrt2)/2\), and subsequent square-root increments from \(6\) are smaller than those from \(3\). Across at most five windows with \(u_i^2\le1/2\), the cost is at most \((5/4)(\sqrt{s_j}-\sqrt2)\), below that level’s gain.

A never-activated window has \(M_i=5\). Its penalty is less than \(1/160\), since \(g(5)-2<1/80\) by \(5\cdot161^2-360^2=5\). To pay it, choose a vertex in level \(i\). It and all its block neighbors have block degree at most five. If it is not armed, a neighbor is armed by the logged exclusion of adjacent low-degree unarmed vertices. Charge that armed root. A root can be chosen only by its own or its two neighboring levels, so its total bill is less than \(3/160<1/40\). This uses only the \(N/40\) balance, never the \(3e/5\) reserve.

Combining gives \(R\ge h+3e/5+F(d)\), where
\[
F(d)=\sqrt{2d}-2-\tfrac74\bigl(g(d+3)-2\bigr).
\]
The same square-root increment bound gives \(F(d)-F(8)\ge(\sqrt2-7/8)(\sqrt d-\sqrt8)\). Finally, \(F(8)=11/2-105/(8\sqrt{11})>3/2\) because \(32^2\cdot11-105^2=239>0\). With \(\mathrm{rad}\le h+1+e\), this leaves a margin greater than \(1/2\) without a length-two arm and greater than \(1/10\) with one.
