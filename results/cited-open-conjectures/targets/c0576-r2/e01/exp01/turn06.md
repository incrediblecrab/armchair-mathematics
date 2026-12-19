REPORT:

**No counterexample was found.** There is an exact reason that perturbing the path often preserves equality: on \(AG(3,q)\), for every prime power \(q\), **every integral combinatorially nef class with \(a-\max_H b_H=1\) has \(Q(1)=-\chi_M([L_D^{-1}])=0\)**. This does not require bigness.

To see this, fix a heaviest plane \(T\), with \(b_T=h=a-1\). For each line \(L\subset T\), write \(c=c_L\) and \(e_G=b_G-c\) for the \(q\) other planes through \(L\). The interval \([\varnothing,G]\) gives \(e_G\ge0\), and \([L,E]\) gives \(\sum_G e_G\le a-h=1\), since those planes together with \(T\) partition \(E\setminus L\) outside \(L\). Thus every excess is zero or one. A plane parallel to \(T\) also has weight at most one by \([\varnothing,E]\).

Every line \(K\not\subset T\) lies in a plane \(G\) meeting \(T\) in a line \(L\). The interval tests give \(c_K+c_L\le b_G\): use \([\varnothing,G]\) for disjoint lines and \([K\cap L,G]\) for intersecting lines. Hence \(c_K\le1\), so \(K\) contributes nothing to \(Q(1)\). For each \(L\subset T\), combining its cubic term with those of its \(q\) noncentral planes cancels the excesses and leaves
\[
q\left[\binom c3-c\binom c2+2\binom{c+1}3\right]=0.
\]
The central term cancels \(\binom{a-1}{3}\). This accounts for the entire cubic at \(t=1\).

**At gap two**, I exhaustively tested \(AG(3,2)\) for \(h=\max_H b_H=2,3,4,5\), allowing all 28 line weights and all 14 plane weights to vary. Counts are after symmetry reduction and initial necessary bounds:

| \(h\) | \(a\) | Assignments with \(Q(1)<0<V\) | Passed local cuts | Also passed \([\varnothing,E]\) |
|---:|---:|---:|---:|---:|
| 2 | 4 | 0 | 0 | 0 |
| 3 | 5 | 17,896 | 0 | 0 |
| 4 | 6 | 29,720 | 464 | 0 |
| 5 | 7 | 91,338 | 322 | 0 |

All 786 local survivors failed the empty-flag test by exact integer separators: nonnegative weights \(w_G\) satisfying \(\sum_{G\ni p}w_G\le d\) at every point but \(\sum_G w_Gz(G)>da\). Thus their negative signed Euler characteristics are not counterexamples.

The radius-three integral perturbations around both seeds at the tested scales likewise yielded no counterexample. The gap-one direction is ruled out for the whole affine family; the gap-two results support the conjecture in the tested range, not in general.
