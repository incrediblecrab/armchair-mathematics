REPORT:

**No counterexample exists in the proposed GL(5) family, including when \(t>u>0\).** An exact vertex computation shows that its Littlewood–Richardson tableau polytope has integral vertices for every valid integer parameter choice. This rules out the hypothesis as a source of counterexamples, not just within the search bounds. It does not settle the conjecture for other triples.

The bounded search tested 175,551 representatives with \(0\le a\le b\le10\) and \(0\le h\le8\). Of the 13,685 with \(F(1)=3\), exactly 4,536 gave \((F(2),F(3))=(5,7)\) and 9,149 gave \((6,10)\). In the priority case \(t>u>0\), the respective counts were 3,270 and 1,047. An independent cell-by-cell LR tableau count agreed in all 311 cross-checks.

**Family-wide certificate.** At scale one, use the five row-count vectors in the hypothesis, set \(w=(x,y,y+z-x)\), and eliminate \(u=3(a+b+2h)-2r-s-t\). Write \(p=(a,b,h,r,s,t)\). To rebuild the inequality matrix \(Aw\le Bp\), take the nonnegativity slacks of all row counts \(n_{ij}\) and of \(a,b,h,q,s-a,r-s,s-t,t-u,u\). With \(L=(a+2h,a+h,a,0,0)\) and \(C_{ij}=\sum_{\ell<i}n_{\ell j}\), add the ballot and strict-column slacks
\[
C_{ij}-C_{i,j+1}-n_{i,j+1}\quad(j=1,2),\qquad
L_{i-1}+\sum_{k<j}n_{i-1,k}-L_i-\sum_{k\le j}n_{ik}
\quad(i>1,\ j=1,2,3).
\]
Dropping zero rows, dividing by positive gcds, and deduplicating gives 29 inequalities.

For each independent three-row basis \(I\), put \(D=|\det A_I|\) and \(N=D A_I^{-1}B_I\). The candidate vertex is \(Np/D\); feasibility requires \((DB-AN)p\ge0\). The 628 bases with \(D=1\) are integral immediately. Of the 56 with \(D=2\), one has even \(N\). For each of the other 55, opposing primitive rows \(g,-g\) of \(DB-AN\) force \(gp=0\). Enumerating \(p\bmod 2\) leaves **no** residue satisfying these equalities with \(Np\not\equiv0\). The sole \(D=4\) basis likewise eliminates all 3,072 nonintegral residues modulo four using the forced equalities
\[
b+3h-r=0,\qquad a+2h-r+s-t=0,\qquad 3a+3b+5h-2r-s-t=0.
\]
There are no other basis determinants.

Thus when \(F(1)=3\), the polytope has integral vertices and exactly three lattice points. It is either a segment of lattice length two or a triangle with no other lattice points, hence unimodular in its plane by Pick’s theorem. Stretching dilates that same polytope, so its count is respectively **\(2M+1\)** or **\(\binom{M+2}{2}\)** for every \(M\ge1\).
