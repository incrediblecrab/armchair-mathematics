REPORT:

**The clipped-apex hypothesis is ruled out.** For every \(z\in[-5/32,5/28]\), the moving star has \(A<14/5\) and \(B<2/5\). A single dictionary design attains \((23/8,7/16)\), beating every star by more than \(3/40\) in \(A\) and \(3/80\) in \(B\). Thus no parameter, nonnegative support direction, or diagonal rescaling of this family gives a counterexample. This does not settle \(\Sigma\) for other designs.

**Exact branch test.** Write \(h=7/8+z/5\). The leaf abscissae \(l,r\) are the unique roots in \((-3,-1)\) and \((2,6)\), respectively, of
\[
f_L=2l^2+(2+h-3z)l-3z,\qquad
f_R=r^2-(2+h+3z/2)r+3z.
\]
The bracket endpoint signs are respectively \((+,-)\) and \((-,+)\) throughout the rail. Both leaves have negative height, and their cables cross \(v=0\) at \(2l/3<0<2r/3\), so the barycentric masses and both conductances are positive. Since \(J_{LR}=0\), the three-state balance formula gives \(B=2v_Lv_R\); orthogonality then gives \(A=-2lr/3\). At \(z=0\) the masses in hub–left–right order are \((1/3,4/9,2/9)\), giving exactly \((529/192,49/128)\).

For each slack \(g\) below, I eliminated \(r,l\) using \(\operatorname{Res}_l(f_L,\operatorname{Res}_r(f_R,g))\). The table gives its primitive coefficients in descending powers of \(z\) and the Sturm variations at the rail endpoints.

| Slack \(g\) | Resultant coefficients | Variations | \(g(0)\) |
|---|---|---|---:|
| \(14/5-A\) | \(732800,77980,1731849,-231035,-147490\) | \(2,2\) | \(43/960\) |
| \(2/5-B\) | \(126976,574784,527024,-343995,-143055\) | \(1,1\) | \(11/640\) |

Neither resultant vanishes on the closed interval. Both slacks therefore stay strictly positive on the continued branch.

**Exact dictionary frontier.** Put \(H_- =(-5/32,27/32)\), \(H_+=(5/28,51/56)\). The three Pareto vertices are attained by paths \(X-H_--H_+-Y\). Each design can be rebuilt by setting the middle conductance to one, solving (2.1), then normalizing masses and conductances together.

| \(X\) | \(Y\) | \((A,B)\) |
|---|---|---|
| \((-30/101,-2)\) | \((60/173,-2)\) | \((1775/34946,7/4)\) |
| \((-30/101,-2)\) | \((3,-1/2)\) | \((25005/45248,1417/896)\) |
| \((-3/2,-1/2)\) | \((3,-1/2)\) | \((23/8,7/16)\) |

For reproducibility, the table below certifies all four supporting inequalities \(wA+tB\le C\). Set \(R(u,v)=(-v,u)\), \(H_0=(0,7/8)\), and use
\[
U(x)=(c,d/3)+(e/2)Rx+
\sum_{k=1}^4 b_k R(x-H_k)\mathbf1_{\det(D_k,x-H_k)>0}.
\]
The ordered hinge centers are \((H_-,H_0,H_+,H_0)\), with directions \((-1,-2),(-1,-20),(0,-1),(-1,-2)\).

| \((w,t,C)\) | \((c,d,e)\) | \((b_1,b_2,b_3,b_4)\) |
|---|---|---|
| \((0,40,70)\) | \((-16,45,-8)\) | \((0,0,0,0)\) |
| \((17473,52030,91940)\) | \((-37045,50305,-47327)\) | \((16608,3600,33936,0)\) |
| \((2525,5126,9502)\) | \((-6977,4376,-7651)\) | \((2400,3132,2100,0)\) |
| \((8,0,23)\) | \((-15,23,-8)\) | \((0,0,0,12)\) |

For each row, all 16 Definition 8.1 sites satisfy \(wu^2+tv^2+\Lambda x\cdot U(x)\le C\), and all 120 unordered pairs have nonnegative work, checked in exact arithmetic. The dictionary diagonal value is therefore \(L_S=9502/7651\), attained by mixing the last two paths.
