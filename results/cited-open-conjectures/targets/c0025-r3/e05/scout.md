**None of the three proposed classical-group actions is a counterexample.** The \(6{,}336\)-point action has \(\delta\ge 98/297\); the \(351\)- and \(378\)-point actions have \(\delta\ge 137/468\) and \(\delta\ge 71/252\), respectively. These are exact lower bounds, not full derangement proportions, but each exceeds \(89/325\). I do not have a certified result for the Suzuki tower or for the universal question.

**\(\mathrm{PSU}_6(2)\): use Wall’s unitary conjugacy classes.** The relevant reference is G. E. Wall, *On the conjugacy classes in the unitary, symplectic and orthogonal groups* (1963). Write \(U_n\) for the full unitary isometry group over \(\mathbb F_4\). Count in \(\mathrm{SU}_6(2)\), where the triple stabilizer is \(Z\times\mathrm{Sp}_6(2)\). Two disjoint families suffice:

- Under \(\lambda\mapsto\lambda^{-2}\), the 33rd roots give six orbits of length five. For each, the remaining linear eigenvalue is uniquely determined by determinant one. The \(U_6\)-centralizer has order \(33\cdot3\), so these classes occupy \(3\cdot6/(33\cdot3)=2/11\) of \(\mathrm{SU}_6(2)\). Their orders are divisible by 11, which the stabilizer misses.
- Take exactly one cubic eigenvalue orbit, with the remaining eigenvalues in \(\mathbb F_4^\times\). There are two cubic orbits, both of primitive ninth roots, with opposite nontrivial determinants and centralizer order 9 on the cubic block. In \(U_3\), the fraction with a prescribed nontrivial determinant and only linear eigenvalue orbits is \(1/3-1/9\): the only nonlinear possibility for that determinant is one cubic class. Thus this family occupies \(3\cdot(2/9)(1/3-1/9)=4/27\) of \(\mathrm{SU}_6(2)\). **Scalar multiplication preserves each cubic orbit, whereas inversion exchanges them.** No scalar lift therefore has the inverse-paired eigenvalues required of a symplectic matrix.

Both families descend to derangements in the projective action, giving \(2/11+4/27=98/297\). This accounts for the possibility of cycling the three lifts rather than assuming a lift is fixed.

**\(G_2(3)\): use a quaternion subalgebra of the split octonions.** Jacobson’s *Composition algebras and their automorphisms* gives the classical construction. Write the octonions as \(B\oplus B\ell\), with \(B=M_2(\mathbb F_3)\), and let \(t\) act as \(+1,-1\) on the two summands. Its centralizer consists of equal-determinant pairs \((a,b)\in\mathrm{GL}_2(3)^2\) modulo diagonal scalars, of order 576. Two counts in this small centralizer work for **both** norm orbits:

- Take \(a\) nonidentity unipotent (8 choices) and \(b\) of order four in \(\mathrm{SL}_2(3)\) (6 choices). The resulting 48 elements have sixth power \(t\). Any invariant line is therefore in the trace-zero part of \(B\), where conjugation by \(a\) has only a nilpotent eigenline. All 48 derange both actions.
- Take \((u,-v)\) with \(u,v\) nonidentity unipotents. These 64 elements have cube \(t\). On trace-zero \(B\) the only eigenline is again singular. On \(B\ell\), nonsingular eigenvectors correspond to invertible intertwiners between \(u\) and \(v\), with norm a fixed scalar times their determinant. For fixed \(u,v\), those determinants have one square class because every invertible matrix centralizing \(u\) has square determinant. As \(v\) ranges over the eight conjugates, each square class occurs four times. Thus 32 elements derange each action.

Each counted element determines its involution \(t\) by taking a power. Counting over the conjugates of \(t\) therefore gives ambient proportions \(48/576=1/12\) and \(32/576=1/18\), without overcounting. Finally, the cyclic tori of orders 13 and 7 have normalizers of orders 78 and 42, respectively (the standard \(G_2\) torus calculation). The degree-351 unitary stabilizer misses 13; the degree-378 split stabilizer misses 7. Adding these disjoint prime-order families gives
\[
\delta_{351}\ge \frac1{12}+\frac1{18}+\frac{12}{78}=\frac{137}{468},
\qquad
\delta_{378}\ge \frac1{12}+\frac1{18}+\frac6{42}=\frac{71}{252}.
\]

**Suzuki tower: use stabilizer fusion rather than constituent degrees.** The historical sources I would use are the *ATLAS of Finite Groups* for ordinary classes and centralizers, and Brouwer–Cohen–Neumaier’s *Distance-Regular Graphs* for the graph actions. For each actual embedding \(H<G\), let \(F\) be the image of its class fusion. The exact certificate is simply
\[
\delta(G/H)=\sum_{j\notin F}\frac1{|C_G(g_j)|},
\]
since a class fixes a coset exactly when it meets \(H\). This avoids choosing between same-degree characters altogether. I do not recall the verified fusion images for these three embeddings, so I would not infer their zero-class lists from the graph degrees alone.
