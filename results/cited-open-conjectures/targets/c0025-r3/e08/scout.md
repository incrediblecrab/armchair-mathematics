**No counterexample from the \(F_4(2)\) action or any of the six alternating-group actions.** In each case, a disjoint collection of derangements already has mass greater than \(89/325\); no full class fusion is needed. The three \(\mathrm{Co}_1\) actions remain unresolved here. There is a way to test all three without enumerating the \(2^{24}\) vectors.

**\(F_4(2)\).** For \(H=D_4(2):S_3\), an exact lower bound is
\[
\delta(G/H)\ \ge\ \underbrace{\frac1{13}}_{\text{order }13}
+\underbrace{\frac2{17}}_{\text{order }17}
+\underbrace{\frac1{16}}_{\text{regular unipotents}}
+\underbrace{\frac1{28}}_{\text{one order-}28\text{ class}}
=\frac{7247}{24752}>\frac{89}{325}.
\]
The important distinction from the proposed \(B_4(2)\) subtotal is that **\(17\) divides \(|B_4(2)|\) but not \(|H|\)**.

Here is the certificate using the maximal-torus and root-subgroup methods in Carter’s *Finite Groups of Lie Type* (1985).

- Neither \(13\) nor \(17\) divides \(|H|\). The Coxeter torus and the negative \(4\)-cycle torus have orders \(\Phi_{12}(2)=13\) and \(\Phi_8(2)=17\), with normalizer quotients of orders \(12\) and \(8\), respectively. Thus their nonidentity elements contribute \(12/(13\cdot12)\) and \(16/(17\cdot8)\). One way to check the torus calculation: in each case the Weyl element acts irreducibly on the rational root lattice. If a root vanished on the prime-order torus, its Weyl-element orbit would span a full-rank sublattice of index divisible by that prime. But four independent \(F_4\) roots span a lattice of index at most \(8\), by the determinant bound. Hence the generators are regular. The Weyl centralizer has order \(m\) for \(m=12,8\): it embeds in the roots of unity of \(\mathbb Q(\zeta_m)\) and contains the element of order \(m\).
- The regular unipotents have order \(16\) (the Coxeter number is \(12\)). They lie in unique Borels; within each Borel their four simple-root coordinates must all be nonzero. Since \(q=2\), the Borel is its unipotent radical and the resulting mass is \(2^{-4}\). An element of \(H\) of order coprime to \(3\) is \(H\)-conjugate into \(D_4(2):2\leqslant \mathrm{Sp}_8(2)\). An eight-dimensional unipotent matrix in characteristic two has order at most \(8\).
- In the long \(A_2\) subgroup, take a Singer element \(s\) of order \(7\). Its centralizer in \(G\) is \(7\times\mathrm{SL}_3(2)\): in standard \(F_4\) root coordinates its torus exponents are \((1,2,4,0)\bmod 7\), and the roots vanishing on it form the perpendicular short \(A_2\). Take a regular unipotent \(u\) in that factor. It has order \(4\) and centralizer order \(4\), so \(su\) has order and centralizer order \(28\). This class misses \(H\): in \(\mathrm{Sp}_8(2)\) an order-\(7\) element uses a dual pair of irreducible three-dimensional modules, leaving a symplectic plane. Its centralizer \(7\times\mathrm{Sp}_2(2)\) has no element of order \(4\).

**Alternating groups.** A shorter test than splitting classes is to count permutations having a cycle length impossible in \(P\Gamma L_2(q)\). For \(n/2<k\le n-2\), the mass in \(A_n\) having a \(k\)-cycle is exactly \(1/k\): the cycle is unique, and exactly half the permutations on the remaining letters have the required parity. Distinct listed long lengths are disjoint events.

| \(q\) | Impossible cycle lengths used | Certified lower bound |
|---:|---|---:|
| 8 | \(4,5\) | \(31/80\) |
| 9 | \(7,9\) | \(1/7+2/9=23/63\) |
| 16 | \(9,11,13,14\) | \(4/14\) |
| 25 | \(14,17,19,21,22,23,25\) | \(7/25\) |
| 27 | \(15,17,19,20,22,23,25\) | \(7/25\) |
| 32 | \(17,18,19,21,23,25,26,27,28\) | \(9/28\) |

The order test is \(k\nmid f q(q^2-1)\), where \(q=p^f\), except for \(4\) at \(q=8\), \(9\) at \(q=9\), and \(25\) at \(q=25\). In those three cases \(p\nmid f\), and the Sylow \(p\)-subgroups of \(PGL_2(q)\) are elementary abelian. For the two \(k=n-1\) entries the mass is \(2/k\). For \(A_9\), the mass with a \(4\)-cycle is \(1/4-1/16\), correcting for permutations with two such cycles; the mass with a \(5\)-cycle is \(1/5\). They cannot overlap because type \((4,5)\) is odd.

**\(\mathrm{Co}_1\).** The classical Leech-lattice construction in Conway and Sloane’s *Sphere Packings, Lattices and Groups* gives a useful alternative certificate. For a lift \(x\in\mathrm{Co}_0\) of \(g\), let \(N_m(L)\) count norm-\(m\) vectors in \(L\). The three orbit fixed-point counts are exactly
\[
a=\frac{N_4(\Lambda^x)+N_4(\Lambda^{-x})}{2},\qquad
b=\frac{N_6(\Lambda^x)+N_6(\Lambda^{-x})}{2},\qquad
c=2^{\dim_{\mathbb F_2}\ker(g-I)}-1-a-b.
\]
Indeed, a norm-\(4\) or norm-\(6\) pair \(\{\pm v\}\) is unique in its residue class: two distinct pairs would give nonzero lattice vectors \((v+w)/2,(v-w)/2\) whose squared norms sum to less than \(8\), contradicting minimum norm \(4\). So a fixed residue of either type is counted by exactly one of the two fixed lattices. The third count follows by subtraction, not by assuming that a stabilized frame has a fixed axis.

Thus only two short-vector counts and a binary nullity are needed per class. I do not have verified class-by-class counts from memory, so I cannot report a \(\mathrm{Co}_1\) derangement proportion or conclude that the universal inequality is true.
