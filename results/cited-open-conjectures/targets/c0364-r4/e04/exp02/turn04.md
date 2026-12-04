REPORT:

**No counterexample.** The isolated-cell search found **1,037,956** triples \((A,B,\tau)\) with three multiplicity-one corners. Every central coefficient was **exactly \(C=1\)**. Consequently, every one of these triples satisfies \(H(M)=\binom{M+2}{2}\) for **all** \(M\), not just at the tested scales. The construction also admits a cutoff-free exclusion when either straight shape has at most two rows.

**Search scope.** I enumerated 289,770 unordered pairs of nonempty shapes, skipping stack ranks \(\ell(A)+\ell(B)+1\le5\). Both shapes had to fit in a common rows-by-width box from \(4\times6,7\times3,6\times4,5\times5,8\times3,5\times6,4\times8,6\times5\); overlaps were counted once. The initial \(4\times6\) box gave 73,851 qualifying triples. Across the union, 244,735 qualified even with at least three distinct positive parts in **each** factor. LR counts used integer horizontal-strip enumeration with the lattice-word inequalities.

**Rebuildable certificate.** Take
\[
 A=(2,2,2,2),\quad B=(2,1,1,1),\quad \tau=(3,2,2,2,2,1,1,1).
\]
Its corner rows are \(1,5,8\). The three single-deletion coefficients are \((1,1,1)\), and the central count is
\[
 c^{(8,6,6,6,5,3,3,2)}_{(6,6,6,6),(6,3,3,3)}=1.
\]
Stacking gives \(\Delta=(3,3,3,3,2)\) and \(\Omega=(5,5,5,5,3,2,1,1,1)\). Direct LR enumeration of \(c^{M\Omega}_{M\Delta,M\tau}\) gave **3, 6, 10** at \(M=1,2,3\); separately, every Pieri summand was one.

The all-scale certificate is short. For a Pieri summand with corner counts \(n_1+n_2+n_3=M\), adding the corresponding corner hives shows it is positive. Put \(t=\max n_r\). Adding \(t-n_r\) fixed hives of each corner type injects this summand's hives into the \(t\)-fold stretch of the central triple. Since \(C=1\), multiplicity-one stretching makes that target a singleton. Thus each of the \(\binom{M+2}{2}\) summands is exactly one.

**Why increasing the width of a two-row factor cannot help.** Write \(B=(p,q)\). For an output \(V\), form the side vector
\[
 x(V)_i=\min(V_i,A_{i-1})-\max(A_i,V_{i+1}),
 \qquad x(V)_{\rm last}=p-q,
\]
with \(A_0=\infty\) and zero padding. By two applications of Pieri and the two-row Jacobi–Trudi identity, \(c^V_{A,B}\) is the \(SL_2\) invariant multiplicity for these sides: the intermediate row endpoints range independently from \(\max(A_i,V_{i+1})\) to \(\min(V_i,A_{i-1})\). I checked this reduction against direct LR tableaux on **138,067 coefficients**.

Let \(D=x(\tau)\), using the formula before deleting a cell. The three corner deletions give three distinct signed unit moves from \(D\): deleting in row \(r\) either decreases side \(r\) or increases side \(r-1\). The central side vector is the **sum** of those three neighbors. Each neighbor has invariant multiplicity one, so by Proposition 5.5 of the paper it either has at most three positive sides or satisfies a saturated polygon inequality \(2x_j=\sum x_i\).

Here is why the sum still has multiplicity one. The baseline \(D\) is nonnegative, since a negative coordinate would require all three moves to correct that same coordinate. Its slack \(\delta=\sum D_i-2\max D_i\) is odd. If \(\delta<-1\), no neighbor is feasible. If \(\delta=-1\), every feasible neighbor saturates the inequality at the same largest coordinate. For \(\delta\ge1\), there are three possibilities:

- With at most three positive baseline sides, positive slack requires exactly three. Activating a fourth gives a strict polygon and hence multiplicity at least two. So all unit neighbors stay on the original three sides.
- With at least four positive sides and \(\delta=1\), the largest coordinate is unique. Every saturated neighbor saturates there; any move reducing support to three must delete a nonmaximal one and therefore also saturates there.
- With at least four positive sides and \(\delta\ge3\), no move can saturate. Three distinct unit neighbors would therefore require four positive sides, three of them ones, but then \(\delta=3-\max D_i<3\).

Thus the central sides either have support at most three or share a saturated inequality. Their invariant multiplicity is positive and at most one, so \(C=1\) without any rank or width bound.

**Verdict:** this route is dead for either factor of at most two rows and throughout the enumerated boxes. For larger factors outside those boxes it remains unexcluded; the computation favors the conjecture but does not settle it.
