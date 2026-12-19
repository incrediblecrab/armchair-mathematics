**None of the proposed actions is a counterexample.** In each case, one can exhibit derangements of total mass strictly greater than \(89/325\), without computing the entire stabilizer fusion. This supports the proposed bound for these actions; it does not settle Question 2.24 in general.

**1. \({}^2E_6(2)\) on the conjugates of the graph involution.** Carter’s Weyl-group class tables and the maximal-torus counting formula give a lower bound of **\(2/11+2/19=60/209\)**. In particular, the primes missing from \(F_4(2)\) already suffice.

Work in the simply connected cover. Its center has order \(3\), so passing to the simple quotient does not change the proportion of elements whose order is divisible by \(11\) or \(19\). This property depends only on the semisimple part. The maximal-torus formula therefore computes its proportion by averaging its proportion in each torus \(T_w\), with weight \(1/|C_W(w)|\). For the graph twist, \(|T_w|=|\det(2I+w)|\) with \(w\in W(E_6)\). Just three terms of the average suffice:

| Carter class of \(w\) | Characteristic polynomial | \(|C_W(w)|\) | \(|T_w|\) | Contribution |
|---|---|---:|---:|---:|
| \(A_4\) | \(\Phi_5(X)(X-1)^2\) | 10 | 99 | \((10/11)/10=1/11\) |
| \(A_4+A_1\) | \(\Phi_5(X)(X-1)(X+1)\) | 10 | 33 | \((10/11)/10=1/11\) |
| \(E_6(a_1)\) | \(\Phi_9(X)\) | 9 | 57 | \((18/19)/9=2/19\) |

All other terms are nonnegative. Every element counted is a derangement because its order rules out membership in any conjugate of \(F_4(2)\). This argument does not assume a particular CTblLib fusion or assign unverified class labels.

**2. \(\mathrm{GL}_{2m}(2)\) on \(\mathbb F_4\)-structures.** A single elementary-divisor condition rules out **all \(m\ge2\)**: take the elements for which \(1\) has algebraic multiplicity exactly one. An \(\mathbb F_4\)-linear element has even binary multiplicity at \(1\). A Frobenius-semilinear element, after scalar extension, swaps two summands, so its characteristic polynomial has the form \(\det(X^2I-B)\); this too has even multiplicity at \(1\). Thus every element in the indicated set is a derangement, even for the full semilinear stabilizer.

Such an element has a unique decomposition into its fixed line and the invariant complement \(\operatorname{im}(g-I)\). Consequently its ambient proportion is exactly the proportion \(D_{2m-1}\) of binary invertible matrices of dimension \(2m-1\) with no eigenvalue \(1\). Subspace-lattice Möbius inversion gives
\[
D_k=\sum_{i=0}^{k}\frac{(-1)^i}{\prod_{j=1}^{i}(2^j-1)}
\ \ge\ 1-1+\frac13-\frac1{21}
=\frac27>\frac{89}{325}\qquad(k\ge3).
\]

There is also a small exact check on the proposed Shintani computation: **at \(m=3\) the Frobenius coset alone adds \(461/4096\) of ambient class mass**. Doubling the elementary-divisor block lengths of a binary norm class gives its semilinear type. None of these types is linear at odd \(m\): linearity would require even multiplicity of each block size at every odd-degree irreducible, forcing the half-dimension \(m\) to be even. At \(m=3\), the three partitions at \(X+1\), the degree-\(1+2\) type, and the two irreducible cubics thus contribute respectively
\[
\frac1{32}+\frac1{256}+\frac1{86016}+\frac1{24}+\frac2{56}
=\frac{461}{4096}.
\]

**3. \(\mathrm{PSU}_n(2)\) on unordered orthogonal frames.** Wall’s unitary conjugacy-class parametrization gives the following lower bounds. Work in \(\mathrm{SU}_n(2)\): its center fixes every frame, so the derangement proportion is unchanged in the quotient.

| \(n\) | Disjoint derangement families | Lower bound |
|---|---|---:|
| 5 | Order divisible by \(11\); two order-\(15\) classes | \(2/11+2/15\) |
| 6 | Order divisible by \(11\); regular torus elements of order divisible by \(7\) | \(2/11+1/7\) |
| 7–9 | An irreducible \(5\)-summand with order divisible by \(11\); an irreducible \(7\)-summand with order divisible by \(43\) | \(2/11+6/43\) |

For the common calculation, take \((d,p)=(5,11)\) or \((7,43)\). The degree-\(d\) unitary torus has order \(3p\); its \(3(p-1)\) elements with nontrivial \(p\)-part have eigenvalue orbits of length \(d\) and centralizer \(3p\) on that summand. The resulting mass is \((p-1)/(dp)\). Imposing determinant one leaves this proportion unchanged: the complement supplies the prescribed determinant when \(n>d\), and when \(n=d\) the determinant kernel in the torus has order \(p\). The summand is unique since \(n<2d\); the \(5\)- and \(7\)-summand families cannot overlap since \(n<12\). Neither prime divides the frame stabilizer.

For the two exceptional rows, at \(n=6\) the degree-six torus has determinant kernel of order \(21\), with \(18\) elements of order divisible by \(7\) in eigenvalue orbits of length six. Their mass is \(18/(6\cdot21)=1/7\). At \(n=5\), multiply the four nontrivial fifth-root eigenvalues by \(z\in\mathbb F_4^\times\setminus\{1\}\) and put \(z^{-1}\) on the remaining line. The two choices give distinct determinant-one classes with special-unitary centralizer \(15\). Neither fixes a frame: a monomial element of order divisible by \(5\) must permute the five lines in a single cycle, and determinant one forces its cycle-label product to be \(1\), making its order exactly \(5\), not \(15\).
