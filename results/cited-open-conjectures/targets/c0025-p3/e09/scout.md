**None of the three proposed actions is a counterexample.** Classical Weyl-group methods, Witt’s lemma, and the ordinary Monster table give lower bounds strictly above \(89/325\) in each case. These are deductions from pre-existing tools, not quoted derangement proportions; they do not settle Question 2.24 in general.

**1. \({}^2E_6(2)\) on \(P_2\)-cosets: \(\delta\ge 1259/4199\).** The useful shortcut is to count *all elements of order divisible by a missing prime*, not just the elements of prime order. If \(p\) divides \(|G|\) exactly once and \(G\) has \(k_p\) classes of order \(p\), that proportion is exactly \(k_p/p\). Indeed, for a prescribed \(p\)-part \(x\ne1\), the possible commuting \(p'\)-parts number \(|C_G(x)|/p\): the central Sylow subgroup \(\langle x\rangle\) splits off in \(C_G(x)\). Thus each class of possible \(p\)-parts contributes \(1/p\).

Work in the simply connected cover. The primes \(13,17,19\) each divide its order exactly once, and none divides \(|P_2|\), by the \(\mathrm{SU}_6(2)\) Levi order. Their contributions are disjoint. Indeed, the maximal-torus order formula in Carter’s *Finite Groups of Lie Type* writes a torus order as a product of \(\Phi_d(2)\) of total polynomial degree six. Divisibility by \(13,17,19\) requires, respectively, \(\Phi_{12},\Phi_8,\Phi_{18}\), of degrees \(4,4,6\). No two fit. An element whose order involved two of the primes would have a semisimple part in a torus containing both.

Finally \(k_{17},k_{19}\ge2\). The automorphisms induced on a subgroup of order \(p\) come from its algebraic Weyl-group stabilizer: a normalizing element can be adjusted by an element centralizing the subgroup to normalize a maximal torus containing it. Fusing all generators would therefore require a Weyl element of order divisible by \(16\) or \(18\), respectively. Neither occurs in \(W(E_6)\): \(\Phi_{16}\) has degree eight, and an order-\(18\) element in rank six would have characteristic polynomial \(\Phi_{18}\), with ninth power \(-I\notin W(E_6)\). Hence, without enumerating the 64 semisimple classes,
\[
\delta\ \ge\ \frac1{13}+\frac2{17}+\frac2{19}
=\frac{1259}{4199}>\frac{89}{325}.
\]
The central quotient does not change the coset action’s proportion.

**2. \(\Omega^\pm_{2m}(2)\) on nonsingular vectors: \(\delta\ge1/3\)** for both \(m=4,5\). Witt’s lemma gives two full orthogonal-group orbits on nonzero vectors: singular and nonsingular. Neither splits in \(\Omega\), because the stabilizer of each vector \(v\) contains a symmetry in a nonsingular vector perpendicular to \(v\), of Dickson invariant one. By orbit counting, a uniform element of \(\Omega\) therefore fixes **two nonzero vectors on average**. Its fixed space has even dimension by the Dickson invariant, so if it fixes any nonzero vector, it fixes at least three. Consequently at least \(1-2/3=1/3\) of the elements fix no nonzero vector at all. Those already derange the nonsingular-vector action; no quadratic-form tests on the remaining fixed spaces are needed.

**3. The Monster on conjugates of \(\langle3A\rangle\): \(\delta>0.2787\).** The source here is the ordinary table in the 1985 *ATLAS of Finite Groups*; no normalizer fusion is needed. The primes \(19,31,41,47,59,71\) are absent from \(3\cdot\mathrm{Fi}_{24}'\cdot2\), occur to the first power in \(|M|\), and have respectively \(1,2,1,2,2,2\) Monster classes. Their masses are disjoint since the largest Monster element order is \(119\). Alone they give only \(0.2461\ldots\). The extra contribution comes from **order \(23\) parts**, even allowing for the inverting coset.

There are two Monster classes of order \(23\), with centralizer \(23\times S_4\). The structure can also be recovered from the table: the centralizer order is \(552\), and the complement of its central \(23\) has order \(24\) with no element of order six, since there is no Monster element of order \(138\). Its action on its four Sylow \(3\)-subgroups identifies it with \(S_4\).

If \(g\) with \(23\)-part \(x\) normalizes a subgroup of order three, then \(x\) **centralizes** that subgroup, since \(x\) has odd order. The subgroup must therefore be one of the four in the \(S_4\) factor of \(C_M(x)\). The three double transpositions and six four-cycles normalize none of the four. This certifies a further disjoint deranging mass of \((2/23)(9/24)=3/92\), without assuming that \(g\) centralizes what it normalizes. The exact lower bound is
\[
\delta\ \ge\
\frac1{19}+\frac2{31}+\frac1{41}+\frac2{47}+\frac2{59}+\frac2{71}
+\frac3{92}
\ >\ \frac{89}{325}.
\]
