**I know of no certified counterexample.** The closest older result I know is Fischermann et al., *Wiener index versus maximum degree in trees* (2002): the complete tree minimizes the **sum** of pairwise distances under the degree bound. That favors \(C\), but does not settle the conjecture. The mean distance-row sum \(2W(T)/n\) is only a lower bound on \(\rho(T)\); ordering two lower bounds does not order the spectral radii.

1. **Branch swaps at \(n=77\): screen all swaps with one vector.** Let branches \(A,B\) attach at \(a,b\) in the middle component \(M\), and write \(x(A)=\sum_{v\in A}x_v\). Swapping the attachments changes the distance quadratic form by exactly
   \[
   x^\top(D_T-D_S)x
   =2\bigl(x(A)-x(B)\bigr)\sum_{v\in M}x_v\bigl(d_M(b,v)-d_M(a,v)\bigr).
   \]
   Only branch-to-middle distances change. With the same integer vector \(x=D_S^k\mathbf1\) for every swap, this gives an exact, inexpensive rejection test: discard \(T\) if \(x^\top D_Tx>U(C)\,x^\top x\). A *negative* change is a reason to test \(T\) further, not proof that its spectral radius fell.

2. **Diameter five: the two-list family is exhaustive.** Cutting the unique central edge leaves two rooted trees of height exactly two, so each sorted list of child counts describes its side up to isomorphism. The classical equitable-partition technique loses nothing here: on each side, keep the endpoint, the branch roots of each given child count, and their leaves in separate cells. The distance row-sum quotient \(Q\) has \(\rho(Q)=\rho(D)\), because its positive Perron vector lifts to a positive eigenvector of \(D\). Thus integer Collatz–Wielandt bounds from \(Q^k\mathbf1\) certify the **original** distance radius, not an approximation caused by grouping.

3. **Odd subcubic orders: enumerate subdivision cores.** Suppressing all \(k\) degree-two vertices leaves a unique unrooted tree with only degrees one and three, with \((n-k-2)/2\) degree-three vertices. Recover every rival by distributing \(k\) subdivisions over its core edges, modulo core automorphisms. This includes repeated subdivisions on one edge and subdivisions on internal edges; restricting to distinct pendant edges would miss both. A stronger exact rejection filter than mean transmission is
   \[
   \rho(T)^2\ \ge\ \frac1n\sum_v\left(\sum_u d(u,v)\right)^2,
   \]
   the Rayleigh bound for \(D^2\) at \(\mathbf1\).

None of these results turns the reported \(0.124\) gap into a reversal. For a surviving candidate, the decisive certificate remains an explicit tree and a strict exact separation \(U(T)<L(C)\).
