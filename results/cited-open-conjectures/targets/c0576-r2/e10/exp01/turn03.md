REPORT:
**The \(Q\le -1\) search is infeasible for all three values of \(a\), before imposing positive volume.** In fact, \(Q\) is constant on each tested nef family. Frobenius symmetry alone forces this; translation symmetry is not needed.

| \(a\) | \(Q\) for every nef profile | \(V\) of an explicit attaining profile |
|---:|---:|---:|
| 5 | 3 | 98 |
| 6 | 6 | 152 |
| 7 | 10 | 218 |

The decisive bound is **\(b_H\le2\) for every plane \(H\ne T\)**. Enumerating the 68 planes over \(\mathbf F_2[t]/(t^4+t+1)\) gave 12 external planes disjoint from \(T\), 15 meeting it once, and 40 meeting it twice. In the first two cases, the interval \([H\cap T,E]\) requires disjoint masses of at least \(b_H\) and \(h=b_T=a-2\), from total mass \(a\). Thus \(b_H\le2\).

For each of the ten pairs \(L\subset T\), the enumeration verified that \(x\mapsto x^4\) swaps the four external planes through \(L\) in two pairs. Their heights are therefore \(u,u,v,v\). Write \(c=c_L\). For \(p\in L\), the interval \([p,H]\) forces \(b_H\ge c\) for each plane through \(L\), so \(u,v\ge c\). The interval \([L,E]\) gives
\[
h+2u+2v\le a+4c,\qquad u+v\le1+2c.
\]
If \(c=0\), both heights are at most one; if \(c=1\), both are at least one and their sum is at most three. This proves the bound even on the pairs where a positive line height could restore volume.

Binary line heights contribute zero to the rank-four Euler formula, and now every external plane contributes zero as well. Hence \(Q=\binom{a-1}{3}-\binom{a-2}{3}=\binom{a-2}{2}\) exactly. The table is attained by \(D=a\alpha-(a-2)x_T\), with all other heights zero. All 1,735 strict flat intervals were verified: on \([P,B]\), for each weighted support \((S,w)=(T,a-2),(E,2)\) with \(S\subseteq B\) and \(S\nsubseteq P\), place \(w\) on the least element of \(S\setminus P\). An independent simplicial-degree calculation gave \(V=a^3-(a-2)^3\) and the displayed \(Q\). This rules out the proposed symmetric family, not the conjecture.
