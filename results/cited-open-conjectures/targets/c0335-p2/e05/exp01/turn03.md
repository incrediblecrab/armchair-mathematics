REPORT:

**No counterexample exists.** The exact branch-envelope computation certified the complete tree as the unique minimizer for all 101 pairs \((n,4)\), \(61\le n\le161\). The decisive feature was that every branch’s optimized loss is **strictly increasing in its parent potential**. This gives a rearrangement proof of the stated minimum for every feasible \((n,\Delta)\), not just the tested pairs.

At \((61,4)\), the all-vertex distance matrix gave
\[
\frac{297359702086854807}{10^{15}}
\le \rho(C)\le
\frac{297359702086854808}{10^{15}}.
\]
Four root configurations survived pruning. One was \(C\); each of the other three had \(H_T(\rho(C))-60\le-62611201/625000000\).

**General argument.** Let \(z\) be the minimum distance spectral radius over trees of order \(n\) and maximum degree **at most** \(\Delta\), and take a minimizer \(T\). Write \(A=L+2I/z\). The tree inverse identity gives
\[
A-\frac{\tau\tau^\top}{n-1}=2(z^{-1}I-D^{-1}).
\]
Since \(D^{-1}\) has just one positive eigenvalue, \(1/\rho\), the right side is positive semidefinite for every tree in the class, and singular exactly at a minimizer. Conjugating the left side by \(A^{-1/2}\) therefore gives \(H(z)\le n-1\) throughout the class, with equality at \(T\).

At \(T\), the maximizing potential \(x=A^{-1}\tau\) is in the kernel of \(z^{-1}I-D^{-1}\). Thus it is a Perron vector, positive because \(\sum_v x_v=z\). Root \(T\) at a centroid for the vertex masses \(x_v\). For each parent-child edge \(pc\), subtracting the two distance-matrix Perron equations gives
\[
x_c-x_p=1-\frac{2}{z}\sum_{v\text{ in the subtree at }c}x_v\ge0.
\]
We can consequently number the vertices in nondecreasing potential order, breaking ties so parents precede children.

Completing squares in the hypothesis’s variational formula gives
\[
H_T(z)-(n-1)=\max_x\left[
4x_r-\frac2z\sum_vx_v^2-\sum_{pc}(x_c-x_p-1)^2\right].
\]
Write a branch’s minimized loss at parent potential \(p\) as \(F(p)=ap^2+2bp+c\). If its children have coefficients \(a_i,b_i\), set \(K=2/z+\sum_i a_i\), \(B=\sum_i b_i\). Eliminating the branch-root potential gives exactly
\[
a=\frac K{1+K},\qquad b=\frac{K+B}{1+K}.
\]
Starting with empty child sums proves \(a,b>0\) for **every** branch. Hence \(F\) is strictly increasing on \(p\ge0\).

Now suppose an earlier vertex \(i\) has a free child slot and a later vertex \(j\) has a child. Move that child’s entire branch from \(j\) to \(i\). This cannot create a cycle because the numbering is parent-before-child. Holding outside potentials fixed and reoptimizing the branch gains \(F(x_j)-F(x_i)\). A strict gain is impossible since \(T\) already attains the class maximum \(n-1\). If the potentials are equal, the old potential vector still attains that maximum after the move, and the numbering remains valid. Repeat: each move strictly decreases the integer sum of parent indices over all edges. At termination, child slots are filled in vertex order, with capacities \(\Delta\) at the root and \(\Delta-1\) elsewhere.

Finally, sort the list of parents of the nonroot vertices, retaining each parent’s multiplicity, and assign them in that order to the ordered children. This still gives a tree: the first \(k\) nonroot vertices previously had \(k\) parent occurrences at indices less than \(k\), so the new parent of vertex \(k\) also precedes it. Sorting cannot increase the edge loss: for \(p\le q\) and \(u\le v\), the crossed assignment costs exactly \(2(q-p)(v-u)\) more than the sorted assignment. The sorted tree is precisely \(C\): children are consecutive and the earliest available slots are filled first.

Thus \(H_C(z)\ge n-1\), forcing equality and \(\rho(C)=z\). Since \(C\) attains degree \(\Delta\), it also minimizes over trees of maximum degree **exactly** \(\Delta\). This proves the requested minimality; the general argument does not require uniqueness.
