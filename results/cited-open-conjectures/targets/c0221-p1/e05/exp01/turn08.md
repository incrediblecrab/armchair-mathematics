REPORT:

**No counterexample. The proposed search family can be ruled out:** for \(n=4,5\), every \(m\ge1\), and every ordered residue profile, the formal and classical nullities agree in every bidegree with second-row degree \(2\). This is an exact result for these blocks, not an inference from modular rank ties. It supports Conjecture 1.1 but does not settle it outside this family.

For the requested \(m=127\) starting profiles, the common nullities, in increasing order of \(B\) starting at zero, are
\[
\begin{aligned}
(0,0,1,7)&:\quad 2,10,18,17,10,4,1,0,0,\\
(0,1,3,11)&:\quad 5,16,23,19,10,4,1,0,0.
\end{aligned}
\]
Every \(q=1\bmod101\) rank tied the classical rank for these two profiles. The five-column screens found no strict rank increase either. One illustrates why a modular tie or discrepancy alone is insufficient: at \(r=(0,1,3,11,37)\), \(B=10\), the \(13{,}299\)-column matrix had modular nullity \(13\), but its classical and formal nullities are both \(1\).

**Exact dimensions.** For \(m\ge2\), let \(a\) count residues equal to zero and \(b\) count residues equal to one. In bidegree \((\sum_jr_j+mB-2,2)\), the common nullity is
\[
h_B=U_B-aZ_B-bO_B+\binom a2D_B.
\]
The sequences below start at \(B=0\); omitted entries are zero.

| \(n\) | \(U\) | \(Z\) | \(O\) | \(D\) |
|---|---|---|---|---|
| 4 | 10,25,30,22,10,4,1 | 4,7,5,2 | 1,2,2,1 | 1,1 |
| 5 | 15,54,105,142,141,110,68,34,15,5,1 | 5,14,21,21,14,7,2 | 1,3,5,6,5,3,1 | 1,2,2,1 |

For \(m=1\), the sequences are \(0,0,5,11,9,4,1\) and \(0,0,9,31,56,66,54,33,15,5,1\), respectively. In particular, **neither degree above \(\binom n2\) has a classical survivor** in any tested placement type.

**Certificate for formal equality.** First allow all placements \((b,c)\), with \(|b|=B,\ |c|=2\), before deleting infeasible coordinates. Give column \(j\) the independent-parameter weight \(x_j(b)=u_j+vb_j\). For each permutation \(\pi\), define
\[
w_\pi(x)=\frac{\prod_jx_j}{\prod_{i=1}^n(x_{\pi_1}+\cdots+x_{\pi_i})}.
\]
Attach to \(\pi\) a linear functional \(\lambda_\pi\) on quadratic monomials \(y^c\). If \(\pi'\) swaps adjacent entries \(i,j\) of \(\pi\), impose
\[
(\lambda_\pi-\lambda_{\pi'})((y_i-y_j)y_h)=0\qquad(1\le h\le n).
\]
These integer constraint matrices had rational ranks \(138\) of \(240\) columns and \(1110\) of \(1800\) columns, leaving spaces of dimensions **102** and **690**.

Set \(E_B\lambda(b,c)=\sum_\pi w_\pi(x(b))\lambda_\pi(y^c)\). The key identity for the paper’s deletion row is
\[
\sum_j x_j(a)E_B\lambda(a+ke_j,z+te_j)
=\sum_j x_j(a)E_{B-k}\lambda(a,z+te_j),\qquad t=0,1,2.
\]
To verify it, write \(w_\pi(x)\) as the integral of \(\prod_j x_js_j^{x_j-1}\) over \(0<s_{\pi_1}<\cdots<s_{\pi_n}<1\). In the difference of the two sides, integration in \(s_j\) gives boundary terms from \(s_j^{x_j}(s_j^{vk}-1)\). The outer terms vanish; across an adjacent \(i,j\) wall the coefficient is the jump functional applied to \(y^z(y_i^t-y_j^t)\). This vanishes for all three \(t\), including the collision \(t=2\) because \(y_i^2-y_j^2=(y_i-y_j)(y_i+y_j)\). The resulting identity is rational in the parameters.

The pure identity nests \(\ker E_B\subseteq\ker E_{B-1}\), and the mixed identities make \(E_B(\ker E_{B-1})\) harmonic. Thus the harmonic lower bounds telescope. At \(T=\binom n2\), \(E_T\) is injective: set \(u_j=v=1\), take \(b\) through the permutations of \((0,\ldots,n-1)\), and order both \(b\) and \(\pi\) lexicographically. The scalar matrices \([w_\pi(1+b)]_{b,\pi}\) have determinants **548** and **911** modulo \(1009\), of sizes \(24\) and \(120\). The resulting total lower bounds \(102,690\) equal the sums of the classical \(U\) sequences. Since specialization to \(u_j=1,v=0\) bounds each generic nullity above by its classical value, equality follows **degree by degree**. The same rank bounds sandwich every line \(u_j=1+qr_j,\ v=qm\).

**Why the feasibility boundary does not create a loss.** Deleting infeasible input coordinates sends unrestricted harmonics to feasible harmonics: every summand of a feasible residual row has a feasible input. I checked surjectivity of this projection **over \(\mathbb Q\) at \(q=0\)**. For each placement \(c\), shift by \(s_j=\max(0,\lceil(c_j-r_j)/m\rceil)\). In degree \(B-|s|\), use the Artin-basis derivatives of the Vandermonde for the pure kernel, then impose the \(t=1,2\) rows with \(k\le n\) and \(t\le mk\). Comparing the resulting nullity to the rank of the projected unrestricted kernel gave **codimension zero in all 135 four-column and 273 five-column profile-degree tests** for \(m\ge2\), and also in each separate \(m=1\) test. These exhaust the profiles up to permutation because only \(r_j=0,1,\ge2\) affect feasibility for \(m\ge2\).

Finally, unrestricted rank equality means a classical pivot minor remains invertible at \(q=0\), so an unrestricted classical kernel basis lifts regularly to formal \(q\). Its projections therefore retain at least their classical rank. Specialization gives the reverse bound. This rules out a strict formal rank increase even where individual classical harmonic vectors change.
