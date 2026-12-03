REPORT:

**The folding hypothesis proves the statement.** For every tree \(T\) of order \(n\) and maximum degree \(\Delta\), the complete tree \(C_{n,\Delta}\) satisfies \(\rho(C_{n,\Delta})\le \rho(T)\), with strict inequality unless the trees are isomorphic. The decisive calculation is that the Schur-complement kernel is **entrywise positive** at the folded tree’s Perron root.

**Exact comparison for one fold.** Embed \(T\) in the infinite \(\Delta\)-regular tree, with \(\Delta\ge3\); the smaller feasible degrees are trivial. Let \(\sigma\) exchange the halves of an edge or two branches at a vertex, fixing the rest in the latter case. A fold moves every singly occupied mirror pair to the preferred side and retains every doubly occupied pair. Connectivity is preserved: if the subtree meets the reflection center, its two traces, identified on one side, are closed under paths toward the center. The fold replaces them by their union and intersection, which retain that property. If the subtree misses the center, it is unchanged or reflected as a whole. Thus both before and after folding, ambient distances are exactly the graph distances.

Index mirror pairs by their preferred representatives, with \(S\) the singly occupied pairs and \(P\) the doubles. Let \(a\) be the preferred vertex nearest the reflection center. Directly from path lengths,
\[
K_{ij}=d(i,\sigma j)-d(i,j)
      =c+2d\bigl(a,\operatorname{LCA}_a(i,j)\bigr),
\]
where \(c=1\) for an edge reflection and \(c=2\) for a branch exchange.

Write \(E=\operatorname{diag}(\epsilon_i:i\in S)\), where \(+1\) denotes preferred-side occupancy; the folded tree has \(E=I\). On each double use orthonormal sum and difference coordinates \((x_p+x_{\sigma p})/\sqrt2\) and \(t_p=(x_p-x_{\sigma p})/\sqrt2\). Let \(z\) collect all coordinates except \(t\). Grouping same-side and opposite-side distances gives the exact quadratic form
\[
x^\top(D_\epsilon-\lambda I)x
=Q_0(z)-\tfrac12z_S^\top E K_{SS}E z_S
-\sqrt2\,t^\top K_{PS}E z_S
-t^\top(\lambda I+K_{PP})t,
\]
where \(Q_0\) is independent of the signs. Fixed vertices contribute no difference-coordinate terms because they are equidistant from mirrored vertices.

On the finite preferred-side subtree spanning \(a,S,P\), join \(a\) to ground by a resistance \(c\) and give every other edge resistance \(2\). Its grounded Laplacian \(L\) has inverse entries equal to the shared ground-path resistance: injecting unit current at \(j\) sends it along the unique path to ground. Thus \(K\) is a restriction of \(L^{-1}\). Completing the square in \(t\) gives the maximum
\[
Q_0(z)-\tfrac12z_S^\top E H E z_S,\qquad
H=K_{SS}-K_{SP}(\lambda I+K_{PP})^{-1}K_{PS}.
\]
For every \(\lambda>0\), Woodbury’s identity gives
\[
H=\left[(L+\lambda^{-1}\operatorname{diag}(\mathbf1_P))^{-1}\right]_{SS}.
\]
This adds a finite conductance to ground at each double. The inverse is strictly positive by the discrete minimum principle: a nonnegative unit injection gives nonnegative voltages, and a zero voltage would propagate through the connected subtree to the injection vertex, a contradiction.

Now take \(\lambda=\rho(\text{folded tree})\) and \(z\) from its positive Perron vector. The folded maximum over \(t\) is exactly zero: the Perron vector attains zero and no vector gives a positive value. For the original signs, keeping this \(z\) and optimizing \(t\) gives instead
\[
\tfrac12z_S^\top(H-EHE)z_S
=2\sum_{i:\epsilon_i=+1}\ \sum_{j:\epsilon_j=-1} H_{ij}z_i z_j\ \ge 0.
\]
Rayleigh’s principle therefore gives \(\rho(T)\ge\lambda\), **strictly if both signs occur**. Otherwise the fold is the identity or a reflection of the whole occupied set, so equality entails isomorphism.

**Why the folds reach the complete tree.** Root the ambient tree at an occupied degree-\(\Delta\) vertex \(o\), order its children and all subsequent children, and number slots breadth-first, lexicographically within each depth. Choose any vacant slot \(u\) earlier than an occupied slot \(v\). Reflect about the midpoint \(m\) of their path, choosing the branch isomorphism to exchange \(u,v\); it exists by regularity. Fold toward \(u\).

- If \(u\) is shallower, \(o\) lies on the \(u\)-side of \(m\). Every moved vertex becomes strictly shallower: its old path from \(o\) passes through \(m\), whereas the paths from \(m\) to \(o\) and to its new position share a positive initial segment. Total depth strictly decreases.
- If their depths agree, \(m\) is their lowest common ancestor. Every move preserves depth and goes from the later child branch of \(m\) to the earlier one. It therefore strictly improves the slot’s lexicographic position, regardless of the isomorphism chosen inside the branches.

In either case \(v\) moves to \(u\), and every moved vertex goes to an earlier breadth-first slot. The sum of occupied slot numbers strictly decreases, so termination is finite. The initially full root and first level cannot lose a vertex to an earlier vacancy, preserving maximum degree exactly \(\Delta\). At termination no vacancy precedes an occupied slot: the occupied set is precisely the first \(n\) slots, the paper’s complete tree. Equality throughout would make every fold an isomorphism.

**Explicit arithmetic check.** Take \(T\) with edges \(wa,wb,wc,ap,bq\). Exchange the \(a,b\) branches, matching \(q\) to the *vacant* child slot beside \(p\). The fold replaces \(bq\) by \(aq\), giving \(C_{6,3}\). In vertex order \(w,a,b,c,p,q\), its positive Perron vector is \((2,2,3,3,3,3)\), with eigenvalue \(10\). The two opposite-sign singles have \(H_{pq}=2-4/(10+2)=5/3\). On the original tree the lifted test vector, scaled to integers, is \((4,5,5,6,6,6)\), giving the exact certificate
\[
\rho(T)\ \ge\ \frac{1860}{174}=\frac{310}{29}>10=\rho(C_{6,3}).
\]
The same sign comparison holds at every order; there is no counterexample.
