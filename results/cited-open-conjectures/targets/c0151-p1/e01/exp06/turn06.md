REPORT:

**The tagged 7-cycle construction cannot give a counterexample.** For every integer choice \(t_0,\ldots,t_6\ge4\), the exact computation certifies the stronger bound
\[
s^+(G)\le \frac{4n^2}{9}-\min_i t_i,\qquad n=\sum_i t_i.
\]
Here \(\omega=3\): four disjoint edges would need eight cycle vertices, while \((0,1),(2,2),(4,3)\) form a clique. Thus (3) holds strictly throughout this family. This does not decide the conjecture for arbitrary graphs.

**Starting ray.** Exact root isolation, including both the quotient and tag-contrast eigenvalues with multiplicity, gave \(9s^+-4n^2<0\) for all 104 tested values: \(T=4,\ldots,100\) and \(T=10^3,\ldots,10^9\). At \(T=10^9\), the gap lies between \(-198000000410\) and \(-198000000409\). The normalized ratio \(9s^+/(4n^2)\) nevertheless tends to **one from below**: the three large cells induce a \(2(T-1)\)-regular graph, so \(s^+\ge4(T-1)^2\), and \(n=3T+16\).

**Reproducible all-parameter certificate.** Let \(H_{ik}=1\) if cycle edges \(i,k\) are disjoint, and zero otherwise. For a template \((a,b,c,d)\), form \(W\) with rows in cell order
\[
(4e_1,-ae_3,4e_2,-be_1,4e_3,ce_3,de_1).
\]
Set \(N=W(3I_3-J_3)W^\top\), where \(J_3\) is all ones. Allow all 14 dihedral permutations of the cell indices. Lifting \(N_{ik}/48\) to every vertex pair in cells \(i,k\) gives a positive semidefinite matrix \(X\). Hence \(s^+(A)\le\|A+X\|_F^2\): in an eigenbasis of \(A\), each positive diagonal eigenvalue can only increase on adding \(X\).

Define entrywise
\[
F_{ik}=(48H_{ik}+N_{ik})^2-32^2,\qquad L_{ik}=48H_{ik}(48+2N_{ik}).
\]
Then exactly
\[
48^2\bigl(\|A+X\|_F^2-4n^2/9\bigr)
=t^\top Ft-\sum_{ik}L_{ik}\min(t_i,t_k).
\]
The minimum counts the equal-tag pairs; omitting it would test a different graph.

To reproduce the finite check, enumerate descending size orders \(p\) with \(p_0=0\) and \(p_1\in\{1,2,3\}\), giving 360 orders up to symmetry. Let column \(j\) of \(U\) indicate the prefix \(p_0,\ldots,p_j\), so \(t=Uu\) with \(u\ge0\). For \(M=U^\top F U\), check
\[
M_{jj}+\sum_{h\ne j}\max(M_{jh},0)\le0,\qquad
\sum_{ik} L_{ik}\min(U_{ij},U_{kj})\ge48^2\min_i U_{ij}
\]
for every column \(j\). The first test implies \(u^\top M u\le0\) by \(2u_ju_h\le u_j^2+u_h^2\); the second works because each minimum is linear on the ordered cone.

The five templates were \((2,4,2,4),(2,2,4,4),(3,3,3,3),(1,4,1,4),(1,4,4,4)\). They certified **353 orders directly**. The seven remaining orders required one split each, shown as `order: column pair` (zero-based):
```
0235146: 1,3    0245361: 0,2    0246153: 2,3    0253146: 1,3
0325416: 0,6    0351624: 2,3    0352416: 4,5
```
For a split \((i,j)\), replace column \(j\) by \(U_i+U_j\) in one child and column \(i\) by that sum in the other. These cover \(u_i\ge u_j\) and \(u_j\ge u_i\), respectively. All 14 children passed the same integer checks: **367 certified regions, none unresolved.**
