I don’t know a pre-paper counterexample to either part of Conjecture 4.10. Three older techniques give exact tests tailored to the proposed families; none requires approximating a root.

1. **Maximum matching removed: use two classical orthogonal-polynomial recurrences.** The complete-graph polytope is the type-\(A_d\) root polytope treated by Ardila, Beck, Hoşten, Pfeifle and Seashore in *Root polytopes and growth series of root lattices* (2011). Put \(P_n(y)=i^{-n}A_n(-\tfrac12+iy)\) and \(Q_n(y)=i^{-n}C_n(-\tfrac12+iy)\). These are normalizations of the continuous Hahn family (all four parameters \(1/2\)) and the Meixner–Pollaczek family (\(\lambda=1/2,\phi=\pi/2\)), respectively; both families are in the Koekoek–Swarttouw tables. In the Ehrhart normalization their recurrences are
   \[
   (n+1)^2P_{n+1}=2(2n+1)yP_n-n^2P_{n-1},\qquad
   (n+1)Q_{n+1}=2yQ_n-nQ_{n-1},
   \]
   with \(P_0=Q_0=1,\ P_1=Q_1=2y\). The matching formula in the question therefore gives
   \[
   F=P_d-\tfrac r2(Q_d+Q_{d-2}).
   \]
   The **plus** inside the parentheses matters: rotating the degree-\((d-2)\) term with \(i^{-d}\) contributes a minus sign. Differentiating the recurrences gives the proposed Laguerre test entirely in rational arithmetic. Orthogonality of the two families separately does not establish real-rootedness of this combination.

2. **Bipartite ties: extract one coefficient per block, then use Sturm counts.** For \(|h|\le s\), set \(u=\lfloor(s+h)/2\rfloor,\ v=\lfloor(s-h)/2\rfloor\). Ordinary generating functions give
   \[
   B_a(s,h)=[x^uy^v]\frac{(1-xy)^{a-1}}{(1-x)^a(1-y)^a}.
   \]
   Indeed, one coordinate contributes \((1-xy)/((1-x)(1-y))\) by positive and negative mass. The allowed mass pairs are \((u-j,v-j)\), so summing them introduces \(1/(1-xy)\). This avoids the norm-by-sum convolution. For a quick rejection test, let \(f,g\) be the rotated parent and deletion polynomials with positive leading coefficients. Weak interlacing implies \(f'g-fg'\ge0\) on the real axis: after common-factor cancellation, \(g/f\) has simple poles with positive residues. Thus a negative rational evaluation flags a pair for the requested Sturm certificate. For the root-count difference, common factors contribute equally on both sides of every cut; for the individual real-rootedness checks, retain them.

3. **Heterogeneous parts: use a one-large-part control and total positivity.** At fixed \(N\), the individual correction is itself a difference of graph Ehrhart polynomials:
   \[
   E_a=H_{K_N}-H_{(a,1^{N-a})}\qquad(1\le a<N).
   \]
   This gives a control family for the knapsack calculation and explains why centered-parity interpolation works for each correction separately: both graphs are connected and have the same dimension and reflexive Ehrhart symmetry. There is also a stronger test for any partition returned by the optimization. Write \(H(-\tfrac12+z)=z^{d\bmod2}p(z^2)\). Part (i) requires **every zero of \(p\) to be real and nonpositive**. By the classical Aissen–Schoenberg–Whitney theorem, the coefficient sequence \((c_j)\) of \(p\), padded with zeros, must therefore have all minors of its Toeplitz matrix \((c_{j-i})\) nonnegative. A single negative minor is an exact certificate even if no coefficient is negative. Unlike a single coefficient, a minor is not additive over parts, so this is a test of a recovered partition, not a replacement knapsack objective.

These identify certificate-producing tests, but I have no evaluated negative value, minor, or root-count discrepancy to report.
