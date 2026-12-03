**The two orthogonal actions and all four symplectic actions can be ruled out as counterexamples.** The closest lower bound below is \(1222/4455>89/325\) for \(\Omega^-_{10}(2)/A_{12}\). For the Rudvalis action I know a character-table test, but not its result from memory. None of this settles Question 2.24 in general.

**Orthogonal actions.** The classical sources I would use are Kleidman–Liebeck, *The Subgroup Structure of the Finite Classical Groups* (1990), for the deleted permutation modules, and G. E. Wall, “On the conjugacy classes in the unitary, symplectic and orthogonal groups” (1963), for the primary-space centralizers. The following bounds are deductions, not numerical results I attribute to those sources.

There is a shortcut to full class fusion. Give each \(H\)-class represented by \(h\) mass \(1/|C_H(h)|\). Its image class in \(G\) has mass \(1/|C_G(h)|\), which is no larger. The \(H\)-masses sum to one, whereas the **distinct** image masses sum to \(1-\delta\). Thus any mass loss proved on selected cycle types is a lower bound for \(\delta\); omitted types cannot undo it.

| \(H\) | Cycle type | Mass in \(H\) | Upper bound on image mass in \(G\) |
|---|---|---:|---:|
| \(A_9\) | \(9\) | \(2/9\) | \(2/27\) |
| | \(5,3,1\) | \(2/15\) | \(1/15\) |
| | \(6,2,1\) | \(1/6\) | \(1/12\) |
| \(A_{12}\) | \(11,1\) | \(2/11\) | \(2/33\) |
| | \(9,3\) | \(2/27\) | \(2/162\) |
| | \(10,2\) | \(1/10\) | \(1/30\) |
| | \(9,1^3\) | \(1/27\) | \(1/81\) |

For \(A_9\), a 9-cycle centralizes independent rotations of orders 9 and 3 on its degree-six and degree-two primary spaces. For \(5,3,1\), the two alternating classes fuse **in \(\Omega\)**: multiply an odd coordinate conjugator by a symmetry in the nonsingular fixed plane. Both factors have Dickson invariant one, so the resulting conjugator has invariant zero. For \(h\) of type \(6,2,1\), the restrictions of \(h^3\) to \(C_V(h^2)\) and its orthogonal complement each have \(h^3-I\) of rank two. Extended separately by the identity, they give two independent commuting involutions in \(C_\Omega(h)\), in addition to its element of order three.

For \(A_{12}\), the 11-cycle lies in a torus of order \(2^5+1=33\). Type \(9,3\) centralizes \(C_9\times\mathrm{GU}_2(2)\), of order 162, on its degree-six primary space and its two copies of the degree-two primary module. The unitary factor lies in \(\Omega\) because its ranks over \(\mathbb F_2\) are even. For \(10,2\) and \(9,1^3\), the odd part has four coordinate orbits of lengths \(5,5,1,1\) and \(9,1,1,1\), respectively. In the deleted quotient their fixed plane is minus type: each nonzero vector is represented by a pair of orbits of total weight \(2\bmod 4\). The element acts trivially on this plane, even in the \(10,2\) case, where it swaps both pairs modulo the all-ones vector. Its order-three rotations therefore supply the extra centralizer factor in both rows.

Subtracting the last column from the preceding one gives, respectively,
\[
\delta(\Omega^+_8(2)/A_9)\ge \frac{161}{540},
\qquad
\delta(\Omega^-_{10}(2)/A_{12})\ge \frac{1222}{4455}.
\]

**Symplectic decompositions.** Wall’s parametrization, or the maximal tori in Carter’s *Finite Groups of Lie Type* (1985), gives a short test that accounts for exchanges. Work in \(\mathrm{Sp}_4(q)\), where the stabilizer is \(\mathrm{SL}_2(q)\wr S_2\). In the cyclic torus of order \(q^2+1\), every element other than \(\pm I\) has an odd prime divisor absent from the stabilizer. These elements have centralizer \(q^2+1\) and occur in Frobenius orbits of four, giving derangement mass \((q^2-1)/(4(q^2+1))\).

For \(q\ge5\), also take the generators of the cyclic torus of order \(q^2-1\) acting on a totally isotropic plane and its dual. A generator cannot preserve both nondegenerate planes of a decomposition: its order exceeds \(\operatorname{lcm}(q-1,q+1)\). It cannot exchange them either: its square would have conjugate restrictions to the two planes, each of order \((q^2-1)/2>q+1\), impossible for a semisimple element of \(\mathrm{SL}_2(q)\). These generators add \(\varphi(q^2-1)/(4(q^2-1))\). For \(q=3\), use instead one projective regular-unipotent class of order nine and centralizer nine; the stabilizer has no element of order nine. The resulting lower bounds for \(q=3,5,7,9\) are **\(14/45,\ 49/156,\ 97/300,\ 141/410\)**, all above the target.

**Rudvalis.** The source I would use is the *ATLAS of Finite Groups* (1985), with the ordinary tables and subgroup fusion as represented in the GAP Character Table Library. For a verified fusion \(f\) from the **full** \({}^2F_4(2)\), the exact calculation is
\[
\pi(c)=|C_{\mathrm{Ru}}(c)|\sum_{D:\,f(D)=c}\frac1{|C_H(d)|},
\qquad
\delta=\sum_{c\notin\operatorname{im}f}\frac1{|C_{\mathrm{Ru}}(c)|},
\]
where \(c\) indexes a parent class and \(d\in D\). The independent check is that the induced character has degree 4060 and decomposes as \(1+\chi_{783}+\chi_{3276}\). I do not recall the verified fusion image or zero-class list, so I would not assign a sign to the Rudvalis comparison.
