REPORT:

**No counterexample exists in the proposed slice.** For all 27 choices of \((a,c_{34},c_{78})\), the exact-cover model with necessary nefness constraints gives \(V-27Q\le 19\). An integral counterexample would have \(V\ge1\) and \(Q\le-1\), hence \(V-27Q\ge28\).

The table gives certified upper bounds on \(V-27Q\), taking the **maximum** over \(c_{78}=0,1,2\) in each cell:

| \(a\) | \(c_{34}=0\) | \(c_{34}=1\) | \(c_{34}=2\) |
|---:|---:|---:|---:|
| 7 | −62 | −17 | −11 |
| 8 | −107 | −62 | 19 |
| 9 | −263 | −218 | −137 |

**Certificate.** Write \(L_1=12,L_2=34,L_3=78\), with heights \(c_i\). There are 100 triple-cover rows outside \(T\) and 135 admissible block orbits before assigning heights. For an exterior block \(H\), the flag \(\{H\}\) forces \(b_H\ge\sum_{L_i\subset H}c_i\), since the marked pairs are disjoint. The interval \([H\cap T,E]\) gives \(b_H\le 3+z(H\cap T)\): the demands from \(H\) and \(T\) outside their intersection use disjoint parts of the supply. When the intersection is a pair, the remaining incident planes have nonnegative demands. Finally, the intervals \([L_i,E]\) bound the total exterior uses \(u_i(H)=\mathbf1_{L_i\subset H}(b_H-c_i)\) by \(C=(3,3,a-c_3)\).

To reproduce the bound, for each allowed block-height choice let \(I=\{i:L_i\subset H,\ c_i>0\}\). Its losses in the supplied rank-four formulas are
\[
v=b^3+\sum_{i\in I}(2c_i^3-3bc_i^2),\qquad
q=\binom b3+\sum_{i\in I}\left(2\binom{c_i+1}3-b\binom{c_i}2\right).
\]
Its gain in \(V-27Q\) is \(g=27q-v\). Charge each positive gain to the first \(i\in I\) with \(u_i>0\), and let \(\rho_i\) be the maximum charged ratio \(g/u_i\), or zero if none. Exact rational arithmetic verified \(g\le\sum_i\rho_i u_i\) for every column; orbit multiplicity scales both sides equally. Thus the constant part of \(V-27Q\), including \(T\), plus \(\rho\cdot C\) bounds every cover.

The largest bound occurs at \((a,c_{34},c_{78})=(8,2,2)\). There the constant parts are \((V_0,Q_0)=(235,16)\) and \(\rho=(36,36,0)\), giving \(235-27\cdot16+36(3+3)=19\). No assignment survives to require full interval witnesses or an independent Euler check. This excludes the weighted-cover hypothesis at the stated parameters, not the conjecture in general.
