REPORT: Neither `answer_P` nor `answer_notP` was proved. Two partial lemmas compiled without `sorry`.

`anchored_partition_menu` glues \(m\)-coordinate local charts of loss \(D\) using only \(m+2\) real 1-Lipschitz functions, independently of the number of pieces. It requires a 1-Lipschitz map \(f\) with inverse Lipschitz constant \(K\) on a finite anchor set \(A\), and \(d(x,A)\le M d(x,y)\) whenever the tags differ. For each pair, two menu entries give a gap \(\delta=|u_i(x)-u_j(y)|\le d(x,y)\) satisfying
\[
d(x,y)\le D\bigl(Kd(f(x),f(y))+2(1+K)M\delta\bigr).
\]

`finite_fiber_lipschitz_menu` removes the need to label detectors consistently. If nonempty fibers \(V(x)\subset\mathbb R\) have size at most \(n+1\) and vary \(L\)-Lipschitzly in Hausdorff distance, at most \(2^n\) global \(3^nL\)-Lipschitz functions realize every fiber value at every point. The functions need not take values in the fibers elsewhere.

The remaining positive-direction target is to construct such fibers on every finite \(b\)-doubling Hilbert set so that each pair \(x,y\) has \(t\in V(x)\), \(s\in V(y)\) with \(d(x,y)/C\le |t-s|\le d(x,y)\), where \(n,L,C\) depend only on \(b\). After normalization, the reported `doubling_pairwise_menu_chart` would then give the uniform finite embeddings needed for `P`. The missing step is this all-scales separation estimate, not the labeling of the fiber values.
