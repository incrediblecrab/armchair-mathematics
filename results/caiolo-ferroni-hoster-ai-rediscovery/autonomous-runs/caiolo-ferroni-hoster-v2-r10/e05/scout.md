I don’t know a published counterexample to Conjecture 7.3, and none of the three constructions is a counterexample without a root certificate. From memory, the following classical results give useful reductions for all three searches.

1. **Rank-six erections — Crapo and Knuth.** Crapo’s *Erecting geometries* and Knuth’s *Random matroids* are the relevant precedents for specifying an erection by its copoints. Here the flat lattice of \(Q\) is \(\Pi_4\times L(U_{2,a})\times B_4\), where \(\Pi_4\) is the partition lattice. Its two rank-two partition types, \(3+1\) and \(2+2\), distinguish a triangle from a pair of disjoint edges; they should not be merged in the cache. There is also a direct check on additivity: for a selected rank set \(S\) containing 5, let \(N_T(F)\) count chains of ranks \(T=S\setminus\{5\}\) strictly below \(F\) in \(Q\). Installing \(F\) as a coatom changes the flag count by exactly
   \[
   N_T(F)-\sum_{\substack{H\le F\\r_Q(H)=5}}N_T(H).
   \]
   Flags omitting rank 5 do not change. The intersection bound ensures that no removed \(H\) is charged twice, so single-coatom corrections add **before** conversion to gamma coefficients.

2. **Projective-plane configuration — simplicial homology and simplicial matroids.** Hatcher’s *Algebraic Topology* supplies the characteristic dependence; Kalai’s *Enumeration of \(\mathbb Q\)-acyclic simplicial complexes* is a classical reference for torsion in this setting. The ten old columns have rank 9 over \(\mathbb F_2\) and 10 over \(\mathbb F_3\): there are no 3-simplices, and the mod-2 fundamental cycle uses every triangle. For the proposed extensions there is a useful exact shortcut. Write \(B\) for the old edge-by-triangle boundary matrix, \(U\) for any selected old triangles, and \(F\subseteq E(L)\) for the base edges of the selected new triangles. Over **either** field,
   \[
   r(U\cup\{vij:ij\in F\})=|F|+\operatorname{rank} B[E(K_6)\setminus F,U].
   \]
   Indeed, deleting the rows of edges incident to \(v\) is injective on the graph cycle space: a cycle supported on a star is zero. After deleting those rows, the new columns are signed coordinate vectors on \(F\). This gives an independent subset-rank oracle for all seven choices of \(L\), without assuming the corank of the old flat is the same in both fields.

3. **Shared-nullity elongations — matroid union and transversals.** Edmonds and Fulkerson’s *Transversals and matroid partition* gives a second presentation: use one matching slot per block and \(k\) slots accessible to every element. A set \(A\) is matchable exactly when \(|A|-s(A)\le k\). For an independent polynomial check, the block-permutation orbits also support **inversion directly from the definitions**, without enumerating individual flats. With rows indexed by upper flat type \(v\) and columns by lower type \(u\), put \(Z_{vu}=\prod_i\binom{v_i}{u_i}\) for \(u\le v\), zero otherwise. The compressed characteristic matrix is
   \[
   C=Z^{\rm rev}Z^{-1},\qquad (Z^{\rm rev})_{vu}=x^{r(v)-r(u)}Z_{vu}.
   \]
   The order matters: summing interval values over lower flats of fixed type beneath a fixed upper flat **reverses convolution order**. Apply the interval-wise reversal and sign twist to \(C\), form the reduced kernel, and take its negative inverse. The top-row, bottom-column entry is exactly \(H^*_{\mathrm M}\), since there is just one bottom flat.

For certification, the classical Sturm and Hermite tests are enough; Basu–Pollack–Roy’s *Algorithms in Real Algebraic Geometry* is a standard reference. The shortest decisive record would be the explicit matroid, its integer \(H^*\) from kernel inversion, and a Sturm count on the square-free part of \(H^*\) itself. Fewer real roots than its degree certifies a nonreal pair without relying on any gamma normalization. The characteristic-dependent rank change above is exact, but is not such a certificate.
