REPORT:

**No counterexample exists in the proposed family for \(t\ge 2S\).** The exact search covered all 1,192,014 parameter tuples with \(3\le S\le18\). Of the 14,636 with base coefficient three, 14,276 followed \(2M+1\) and 360 followed \(\binom{M+2}{2}\). All 12,068 hits with \(o,r,s>0\) were linear. The counts at \(M=0,\ldots,6\) certify each screened polynomial by the rank-five degree bound. The following argument removes the cutoff on \(S\).

**Exact count.** Write \(A=(a,b,c)\), \(W=r+s\). Consider integer pairs \((w,u)\) satisfying
\[
0\le w_i\le r,\quad \sum_iw_i=W,\quad
0\le u_i\le A_i-w_i,\quad w_1+u_1\ge o,\quad q\le\sum_i u_i\le p.
\]
Call their real polytope \(G\). Each integer pair contributes \(1+f(w)\) to the LR coefficient, where
\[
f(w)=\min\{s,r-s,w_1,w_2,w_3,r-w_1,r-w_2,r-w_3\}.
\]
Stretching multiplies all margins and bounds by \(M\).

To derive the count, the two overlapping skew rows have Schur function
\[
h_t h_a-h_{t+a-o+1}h_{o-1}=\sum_{i=o}^a s_{(t+a-i,i)}
\]
by Jacobi–Trudi and Pieri, with \(h_{-1}=0\). Multiply next by \(h_b,h_c\). If the three tail rows contribute \(i,j,\ell\) boxes below the long first row, those boxes form three horizontal strips; they cannot interfere with new first-row boxes since \(t\ge2S\). The final \(h_t\) strip interlaces with \(\mu\) precisely when the lower shape extends \((r,s)\) by a horizontal strip of size \(m=i+j+\ell-W\) with \(q\le m\le p\). Thus the multiplicity at \((i,j,\ell)\) is its monomial coefficient in \(s_{(r,s)}h_m\) in three variables. Splitting the weight as \(w+u=(i,j,\ell)\) gives \(G\). The three-letter tableaux of shape \((r,s)\) and weight \(w\) are counted by \(1+f(w)\): the second-row length after letters 1 and 2 ranges from \(\max(0,w_1+w_2-r)\) to \(\min(s,w_1,w_2,r-w_3)\).

**Why three forces one of the proposed laws.** Two integrality facts decide the question.

1. \(G\) is integral. Its points are bounded transportation tables: the first three columns have entries \(w_i,u_i,A_i-w_i-u_i\), and the fourth is \((0,p-\sum u_i,\sum u_i-q)\). Row margins are \((W,p,p)\), column margins are \((a,b,c,p-q)\), and the additional cell capacities are integral. The transportation incidence matrix is totally unimodular.
2. The maximum *real* height \(F=\max_G f(w)\) is attained at an integer pair. Put \(L=\max(0,o-p)\). At height \(h\), the projected \(w\)-coordinates have lower bounds \((\max(h,L),h,h)\), upper bounds \(\min(A_i,r-h)\), and sum \(W\). For \(0\le h\le\min(s,r-s)\), feasibility requires exactly that each interval be nonempty and that the lower and upper sums bracket \(W\). Expanding these tests gives
\[
F=\min\{s,r-s,a,b,c,r-L,a+b-s,a+c-s,b+c-s\}.
\]
Thus \(F\) is integral. At \(h=F\), the integer intervals admit an integer \(w\) of sum \(W\); it lifts to an integer \(u\) by the same interval-sum test.

If \(F=0\), the LR count is just the lattice-point count of \(MG\). An integral polytope with exactly three lattice points is either a segment of lattice length two or a unimodular triangle in its affine lattice. These give exactly the two conjectured laws.

If \(F>0\), a nonsingleton \(w\)-projection already forces **at least four** base tableaux. Indeed, the projection is a box sliced by \(\sum w_i=W\). Its second and third intervals have positive width. Its first can have zero width only if \(L=r\), contradicting positive height, or \(L=a\), forcing \(o=a,\ p=q=0\) and the singleton \(w=A\). Hence a nonsingleton slice has dimension two and at least three integral vertices. Each lifts to a tableau, and the attained positive integer height supplies a fourth. So for base count three the projection must be a singleton. The count then factors as \((1+F)\#(G\cap\mathbb Z^6)=3\), forcing \(F=2\) and \(G\) itself to be one point. Its stretched count is \(2M+1\).

For explicit witnesses in parameter order \((a,b,c,o,p,q,r,s)\), \((2,2,2,2,0,0,4,2)\) has the unique pair \(w=(2,2,2),u=0\) of height two. The quadratic witness \((1,1,1,1,2,1,0,0)\) has \(w=0\) and, at scale \(M\), \(u_1=M,\ u_2+u_3\le M\). The cubic control gives \(1,4,10,20,35,56,84\) at scales \(0,\ldots,6\): it misses the premise by one. This rules out the stabilized family, not the general LR conjecture.
