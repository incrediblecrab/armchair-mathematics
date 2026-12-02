I don’t know a pre-paper counterexample to Conjecture 7.3. The zero-switch binary matroid passes an exact check, but that one case does not settle even the binary family. Three classical techniques give useful tests:

1. **Binary restrictions: Gaussian-binomial incidence calculus.** At mask zero the matroid is \(F_7\oplus U_{2,2}\), so an interval of its flat lattice is a subspace lattice of dimension \(i\) times a Boolean lattice of rank \(j\). Its reversed, sign-twisted characteristic kernel is
   \[
   K_{ij}(x)=(x-1)^j\prod_{h=0}^{i-1}(2^h x-1).
   \]
   In the paper’s convolution recurrence, subflats of type \((a,b)\) have multiplicity \({i\brack a}_2\binom jb\). This gives
   \[
   H^*(x)=8(1+x)^4+106x(1+x)^2+54x^2.
   \]
   Thus the mask-zero quadratic has discriminant \(106^2-4\cdot8\cdot54=9508>0\) and two negative roots. For the full search, write the switches as a \(3\times4\) array with rows \((x_4,x_5)\ne0\) and columns \((x_2,x_3)\). The maps \((x_2,x_3)\mapsto T(x_2,x_3)+x_1b\) induce all \(24\) column permutations, and swapping \(e_4,e_5\) exchanges two rows. There are only **194 mask orbits** under these symmetries: \(330=\binom{11}{4}\) column multisets, of which \(58\) are fixed by the row exchange. For nonzero masks, use the restriction’s Möbius values, not the ambient subspace lattice’s.

2. **Vámos two-sums: sparse paving and pointed two-sum theory.** The classical circuit description of a two-sum, as in Oxley’s *Matroid Theory*, gives an independent check on the subset-rank implementation: circuits avoiding the gluing point \(p\) survive, and two factor circuits containing \(p\) combine with \(p\) removed. Every proposed right graph defines a matroid: its forbidden four-sets intersect pairwise in at most two elements, the sparse-paving criterion. A particularly clean comparison is **\(J=\{01\}\) versus \(J=\{12\}\)** with the left gluing point fixed. The unpointed right factors are isomorphic, but \(p\) belongs to the unique circuit-hyperplane in the first and not the second. This isolates the gluing effect more sharply than matching edge counts alone.

3. **Transversal matroids: Hall deficiency and clone orbits.** Hall’s theorem, in the classical transversal-matroid framework of Edmonds and Fulkerson, gives the rank of a block-count vector without constructing a matching:
   \[
   r(k)=\min_{I\subseteq[5]}
   \left(\left|\bigcup_{j\in I}N_j\right|+\sum_{j\notin I}k_j\right).
   \]
   This is just 32 integer evaluations per vector, independent of \(L\). For an exact interval certificate, fix **both** endpoint flats of types \(u\le v\). The number of intermediate flats of an admissible type \(w\) is then \(\prod_j\binom{v_j-u_j}{w_j-u_j}\), not \(\prod_j\binom{v_j}{w_j}\) unless \(u=0\). Those weights let one reconstruct \(H^*\) directly by Möbius inversion and the defining kernel recurrence. Sturm’s theorem on the square-free part of \(G\) then tests the quartic without relying on a discriminant sign or rounded roots.
