REPORT:

**The proposed free join is a counterexample to Stapledon’s Conjecture 12.2 for \(G=S_3\times C_5\).** Its equivariant numerator is effective in every degree. Its volume on \((e,z),((12),z),((123),z)\) is \((18,12,6)\), which would force sign multiplicity \(-1\) in the permutation representation on the \(z\)-fixed points.

**Explicit polytope.** In \(L_Q=\mathbb Z^3\oplus\mathbb Z\oplus\mathbb Z\), with coordinates \((x,w,h)\) and height \(h\), set \(u=(1,1,1)\) and take the polytope of Example 9.1:
\[
Q=\operatorname{conv}\bigl(\{(0,1,1)\}\cup
\{(-e_i,-1,1),(u-e_i,-1,1):1\le i\le3\}\bigr).
\]
Here \(S_3\) permutes the three \(x\)-coordinates and \(C_5=\langle z\rangle\) acts trivially. For the other factor take
\[
L_R=\{(a,b)\in\mathbb Z^5\oplus\mathbb Z^5:\ \textstyle\sum_i a_i,\sum_i b_i\in2\mathbb Z\},
\qquad R=\operatorname{conv}(2f_1,\ldots,2f_{10}),
\]
where \(f_i\) are the standard coordinate vectors and height is \((\sum_i a_i+\sum_i b_i)/2\). Let \(z\) rotate both blocks one step and let odd permutations exchange the blocks. The counterexample is the 14-dimensional polytope
\[
P=\operatorname{conv}\bigl((Q,0)\cup(0,R)\bigr)
\]
in \(L_Q\oplus L_R\) with summed height. Its cone is the product of the two cones, so the lattice-point series multiply; the homogeneous determinants also multiply. Thus \(\varphi_P[t]=A(t)B(t)\), the product of the two factor numerators.

**Exact effectiveness certificate.** Recomputing \(A\) from fixed lattice points gives the following coefficient vectors in degrees \(0,\ldots,4\), in class order \(e,(12),(123)\):
\[
(1,4,8,4,1),\qquad (1,2,6,2,1),\qquad (1,1,2,1,1).
\]
For reproducibility, at \(w=k-m\), \(0\le m\le2k\), the slice of \(kQ\) consists of the \(x\) satisfying
\[
\max(0,\max_i x_i)\le \frac{2\sum_i x_i+m}{6}\le \frac m2.
\]
Count the integer \(x\) constant on the cycles of \(g\), then multiply the resulting series by \((1-t)^2\prod_{C}(1-t^{|C|})\), over those cycles. This is an exact finite computation: for \(r=\operatorname{ord}(g)\) and \(p=2+\#\mathrm{cycles}(g)\), the fixed polytope has denominator dividing \(r\) by cyclic averaging and dimension \(p-1\). Hence the first \(rp\) counts determine its entire Ehrhart quasipolynomial.

For \(R\), reduction modulo \(2\) in each coordinate leaves a pair of even subsets \((U,V)\) of the five positions, of degree \((|U|+|V|)/2\). These residues form the half-open parallelepiped, so their graded fixed counts give \(B\). Enumeration gives \((1,20,110,100,25)\) for the identity and \((1,0,10,0,5)\) for the block swap. Every nonidentity rotation, with or without the swap, fixes only the empty pair.

Multiplying these characters and taking irreducible inner products gives the full table below. Each triple lists multiplicities of \((\mathrm{triv},\mathrm{sign},\mathrm{std})\) of \(S_3\) at the indicated \(C_5\)-character.

| Degree | Trivial \(C_5\)-character | Each nontrivial \(C_5\)-character |
|---:|---:|---:|
| 0 | (1,0,0) | (0,0,0) |
| 1 | (4,2,1) | (2,2,0) |
| 2 | (21,13,6) | (16,14,4) |
| 3 | (44,38,31) | (42,38,30) |
| 4 | (78,64,68) | (77,64,68) |
| 5 | (72,66,67) | (72,66,67) |
| 6 | (45,37,30) | (45,37,30) |
| 7 | (16,14,5) | (16,14,5) |
| 8 | (3,2,0) | (3,2,0) |

**Nonpermutation certificate.** Since \(B(1)(g,z)=1\), the volume at \((g,z)\) retains the three values \((18,12,6)\) from \(Q\). If the volume were the character of a \(G\)-set \(X\), these would be the character values of the \(S_3\)-set \(X^z\): the commuting elements \(g\) and \(z\) have coprime orders, so a point is fixed by their product exactly when it is fixed by both. But the sign multiplicity in \(\mathbb C[X^z]\) would then be
\[
\frac{18-3\cdot12+2\cdot6}{6}=-1.
\]
No such \(G\)-set exists.
