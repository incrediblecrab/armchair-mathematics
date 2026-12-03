**The 162-point \(PSU_4(3)\) action and both proposed \(G_2(4)\) actions are not counterexamples.** The first has exactly \(1{,}398{,}320\) derangements. For the other two, counting elements that stabilize a *unique* quadratic étale subalgebra gives lower bounds already above \(89/325\). I do not have a certified sign for the two sporadic actions, so these results do not settle Question 2.24.

**\(PSU_4(3)/PSL_3(4)\): an exact class count.** The classical unitary conjugacy-class calculation of Wall and the rank-three action recorded in the 1985 *ATLAS of Finite Groups* give a hand check independent of constructing the McLaughlin permutations. The missed classes are:

| Element order | Sizes of derangement classes, with multiplicity |
|---:|---:|
| 3 | \(560,\ 2\times3{,}360\) |
| 6 | \(45{,}360,\ 2\times90{,}720\) |
| 8 | \(408{,}240\) |
| 9 | \(4\times120{,}960\) |
| 12 | \(272{,}160\) |

The key is to resolve orders 3 and 4 rather than guess their fusion. Write \(H=PSL_3(4)\). An \(H\)-class represented by \(h\) fusing to the \(G\)-class of \(x\) contributes \(|C_G(x)|/|C_H(h)|\) to its fixed-point count \(f_x\). Rank three gives \(\sum_{[x]} f_x^2/|C_G(x)|=3\).

- \(H\) has one order-3 class, with centralizer 9. The ambient centralizer orders are \(81,972,972,5832\). Only 81 is possible: even 972 would contribute \(972/9^2=12\) to the rank. Thus the hit class has 9 fixed points.
- \(H\) has three order-4 classes, each with centralizer 16. If \(a\) fuse to the ambient class with centralizer 96, the two ambient fixed-point counts are \(6a\) and \(3-a\). At orders \(1,2,3,5,7,7\) the counts are respectively \(162,18,9,2,1,1\); these contribute \(19/8\) to the rank. Hence \((6a)^2/96+(3-a)^2/16=5/8\), forcing \(a=1\). **Both** order-4 classes are hit.

There are no other orders in \(H\). The hit order-5 and order-7 classes recover \(1/5+2/7=17/35\). Summing the missed sizes gives \(D=1{,}398{,}320\) and **\(325D-89\cdot3{,}265{,}920=163{,}787{,}120>0\)**.

**\(G_2(4)\): use the opposite orbit to certify derangements.** In the classical octonion construction, let \(K\) be one quadratic étale subalgebra. Its pointwise stabilizer \(H_0\) is \(SL_3(4)\) or \(SU_3(4)\), of index two in its setwise stabilizer. Over the algebraic closure the octonion representation restricts as \(K\oplus V\oplus V^*\), with \(V\) the natural three-dimensional module.

If \(g\in H_0\) has no eigenvalue 1 on \(V\), its odd-order part also has no eigenvalue 1 there, so its fixed algebra is exactly \(K\). Any quadratic étale subalgebra stabilized by \(g\) must be fixed **pointwise by its odd-order part**, since its automorphism group has order two. Thus \(K\) is the only one \(g\) stabilizes, even setwise. Such elements are derangements on the opposite orbit, and counting them over conjugates of \(K\) introduces no duplicates.

| Source \(H_0\) | Fraction in \(H_0\) with no eigenvalue 1 | Result on opposite orbit |
|---|---:|---:|
| \(SL_3(4)\) | \(\ge 1-1/3\) | \(\delta(\text{degree }2016)\ge 1/3\) |
| \(SU_3(4)\) | \(\ge 1-4/15\) | \(\delta(\text{degree }2080)\ge 11/30\) |

Indeed, \(SL_3(4)\) has one orbit on nonzero vectors, and an element fixing one fixes at least three. On nonzero vectors over \(\mathbb F_{16}\), \(SU_3(4)\) has four orbits by Hermitian norm, by Witt’s lemma, and an element fixing one fixes at least fifteen. Burnside’s lemma gives the middle column; the index two gives the last. This deals explicitly with the generator-exchange issue without pooling the actions.

**\(Ru\) and \(Suz\): a character-table test without subgroup fusion.** The classical rank-three graphs give a shortcut beyond using permutation generators. The Rudvalis graph with valency 1755 has nontrivial eigenspace dimensions **783 and 3276**; the Suzuki graph with valency 416 has dimensions **780 and 1001**. In each case rank three forces the permutation character to be \(1+\chi+\psi\), with one irreducible of each indicated degree. Using the ordinary *ATLAS* table, retain candidate pairs for which \(1+\chi+\psi\) is nonnegative integral on every class, then sum the class sizes where it vanishes. If multiple pairs survive but give the same sum, that still certifies \(D\); otherwise the standard permutation representation distinguishes them. I have not evaluated those two zero sets and would not infer their signs from the stabilizers.
