REPORT:

No counterexample was found. The inequality is **strict for every positive weighting of the 7-cell graph and every positive period-five weighting of the 15-cell graph**. Exact computation also ruled out every two-weight ratio on the unrestricted 11- and 15-cell graphs. Unrestricted weights with three or more levels on those two graphs remain unresolved.

In all three constructions, \(\omega=3\): cells \(0,h,2h\) form a triangle, while four cyclic gaps of length at least \(h\) cannot fit in \(4h-1\) positions. Thus a counterexample requires \(R=9s^+/(4n^2)>1\). The finite searches gave these exact enclosures, using the quotient \(Q_{ij}=A_{ij}w_j\) for the base adjacency matrix \(A\). Common scales, rotations, and reflections were removed.

| Cells | Weight alphabet | Ratios tested | Certified interval for \(10^9\max R\) |
|---|---|---:|---:|
| 7, unrestricted | \(1,2,4,8,16\) | 4,595 | \([947695608,947695609]\) |
| 15, period five | \(1,2,4,8,16,32\) | 511 | \([958627769,958627770]\) |
| 11, unrestricted | \(1,4,16\) | 8,292 | \([911705896,911705897]\) |
| 15, unrestricted | \(1,16\) | 1,223 | \([923519307,923519308]\) |

The closest grid point was \((1,1,1,32,32)\) repeated three times, with \(n=201\). Its quotient characteristic polynomial is \(p_0p_1^2\), where
\[
p_0=(x^2-x-32)(x^3-133x^2+286x+256),\qquad
p_1=x^5+67x^4-2113x^2+1024.
\]
Isolating the positive roots over the rationals, counting those of \(p_1\) twice, gives the second interval in the table. The other grid points were bounded using exact squared Frobenius distances to negative-semidefinite matrices, so the exclusions do not depend on floating-point eigenvalue signs.

**Why two whole subfamilies are ruled out.** Write \(k=4h-1\) and \(t=\min_i w_i\). Suppose one can omit \(h-1\) cells of weight \(t\), leaving three disjoint arcs of length \(h\). The retained graph is 3-colorable. If it has \(m_R\) edges, Ando–Lin and interlacing give \(s^-(G)\ge 2m_R/3\). Writing \(D\) for the omitted cells and using \(s^++s^-=w^\top Aw\), this gives
\[
4n^2-9s^+\ \ge\
6\left(\tfrac23n^2-w^\top Aw-\sum_{i\in D}w_i(Aw)_i\right).
\]
Apply Motzkin–Straus to \(w-t\mathbf1\). Since every base degree is \(2h\),
\[
\tfrac23n^2-w^\top Aw\ge \tfrac23(h-1)t(2n-kt),
\qquad
\sum_{i\in D}w_i(Aw)_i\le(h-1)t\bigl(n-(k-2h)t\bigr).
\]
Substitution yields the strict certificate
\[
\boxed{4n^2-9s^+\ge 2(h-1)t\bigl(n-(2h+1)t\bigr)>0,}
\]
since \(n\ge(4h-1)t\). For \(h=2\), omit any minimum cell. For period-five weights at \(h=4\), omit the three copies of any minimum residue: each intervening arc has exactly four cells.

For unrestricted two-level weights \(w=t\mathbf1+b\mathbf1_S\), the exact tests certified **126 of 126** dihedral mask orbits at \(h=3\) and **1,224 of 1,224** at \(h=4\), for all \(t>0,\ b\ge0\). Each certificate lower-bounded \(4n^2-9s^+\) by a quadratic \(at^2+2ctb+eb^2\) and checked in integers that \(a,e\ge0\) and either \(c\ge0\) or \(c^2\le ae\). The attempted all-orders check for unrestricted 11-cell weights did not finish and is not counted.

**The approach to equality is real, but it does not signal a violation.** Give cells \(0,h,2h\) weight \(L\) and all others weight \(1\). The induced \(K_{L,L,L}\) gives \(\lambda_1\ge2L\), while omitting cells \(3h,\ldots,4h-2\) gives the strict certificate above. Hence
\[
\left(\frac{3L}{3L+4h-4}\right)^2\le R<1.
\]
This explicit sequence approaches \(1\) from below for all three \(h\). The tested construction therefore looks unpromising as a source of counterexamples, without settling the conjecture.
