**The disconnected example gives 96 reds, not 18, in its least period.** It refutes the statement if disconnected unions with a common \(h_\Gamma\) are admitted. I cannot verify that scope condition from memory. For the two connected candidates, a pre-existing functional dilogarithm identity gives exact counts without a seed search or an SMT calculation.

1. **Disconnected union: the certificate and the scope issue.** On \(A_2\otimes A_1\), the successive states before return are
   \[
   (1,3),\ (2,-1),\ (-2,1),\ (3,2),\ (-1,-2).
   \]
   Equation (2.2) compares the neighboring label with zero, giving red counts \(2,0,2,1,1\), with no ties. On the square, the first three sweeps give
   \[
   (1,2;3,5)\to(4,3;1,-1)\to(-3,-2;-3,-1)\to(2,1;5,3).
   \]
   The last state is the first with both pairs swapped. This swap commutes with mutation, so the next three states are the swapped copies and the least period is six. In each black batch the two signed gaps are opposites of magnitude two; in each white batch they are opposites of magnitude one. Thus the product is generic, has least period \(30\), and gives \(6\cdot6+5\cdot12=96\) reds. The relevant scope distinction comes from Stembridge’s admissible ADE bigraphs and Galashin–Pylyavskyy’s classification of periodic quivers: for a **connected** union, the commuting adjacency matrices preserve the Perron ray of their sum, forcing uniform Coxeter numbers in *both* directions. Here the blue components have Coxeter numbers two and three. The connected classification does not itself tell us whether Chin imposed its convention.

2. **\(A_5\otimes D_4\): Nakanishi’s functional dilogarithm identity rules out a count mismatch.** Use the positive \(Y\)-variable equal to the red exchange monomial divided by the blue one. For a simply-laced pair, the identity on one parity subsystem, in this convention, is
   \[
   \sum_{m\text{ in }h+h'\text{ sweeps}}
   \frac{L\!\left(Y_m/(1+Y_m)\right)}{L(1)}
   =h\,|\Lambda|\,|\Lambda'|,
   \]
   where \(L\) is the Rogers dilogarithm. The key is to specialize the **positive** \(T\)-system to \(X_i=R^{\lambda_i}\). By the subtraction-free exchange relation, \(\log_R Y_m\) tends to the signed gap in (2.2). At a generic labeling the normalized summand therefore tends to one for red and zero for blue. This proves **120 reds in 12 sweeps**, directly on the \(T\)-image; it never requires that image to meet the negative orthant. Keller’s periodicity theorem for Dynkin pairs is the separate reference for the \(Y\)-periodicity question.

3. **\(B_2\otimes G_2\): folding gives the four individual quotas.** Lift to \(A_3\otimes D_4\) by copying labels along the end-swap and triality orbits. Each lifted comparison has the folded gap, so the same identity gives **48** upstairs reds in ten sweeps. In the stated vertex order the fiber sizes are \((2,1)\otimes(3,1)\). There are three more equations: scaling all labels in the first \(B_2\) fiber by two exchanges its two edge multiplicities, and independently scaling the first \(G_2\) fiber by three does the same there. These are positive diagonal conjugacies of (2.2): each gap is multiplied by the scale at the mutated vertex, so its sign is unchanged. Folding each conjugate therefore gives
   \[
   (a\otimes b)\cdot r=48,\qquad
   a\in\{(2,1),(1,2)\},\quad b\in\{(3,1),(1,3)\}.
   \]
   The four rows are independent, and each sums to twelve. Hence the unique solution is \(r=(4,4,4,4)\): **16 reds total, with four at every vertex**, for every generic labeling over the ten sweeps.
