I don’t know a pre-May-2026 counterexample. **H2 has the strongest literature support for an exhaustive search:** Crapo’s erection theorem makes the proposed exact cover necessary and sufficient, so it can exclude nonrepresentable matroids as well as representable ones. For H1, classical projective geometry reduces the grid to **82 cases**. For H3, the classical 2-sum rank formula gives a small flag-counting recursion even when the fields differ. These are reductions, not computed discriminants; I have no exact certificate against the conjecture, and it may be true.

### H1 — Two transverse pencils

Hirschfeld’s *Projective Geometries over Finite Fields* (2nd ed., 1998) is a reference for the projective-line actions and the geometry of skew lines used here. In the four-dimensional projection, take the coordinate axes to be the skew projective lines \(\mathbb P(U)\) and \(\mathbb P(V)\). For each \(a\in A,b\in B\), keep the joining line minus its endpoints. A related construction is Zaslavsky’s multiplicative gain-graph representation (*Biased Graphs IV: Geometrical Realizations*, 2003): the columns \(e_a-g e_b\) of a complete bipartite gain graph map linearly to \((u_a,-g v_b)\), for \(g\in\mathbb F_q^\times\). Thus the projected example is a **linear image** of that representation; one should not assume it has the original frame matroid’s flats.

Two reductions follow directly from the coordinates:

- **Direction sets.** \(\mathrm{PGL}(2,q)\) is sharply 3-transitive, and complementation preserves orbit equivalence. For \(q=3,5\) there is one orbit per allowed size. For \(q=7\) only size four splits: representatives are \(\{\infty,0,1,2\}\) and \(\{\infty,0,1,3\}\), with cross-ratio orbits \(\{2,4,6\}\) and \(\{3,5\}\). This gives \(2,4,7\) direction-set orbits respectively, hence \(3,10,28\) unordered pairs per rank. Complementation here **classifies** sets of a given size; it does not identify a test with its complementary-size test.
- **A flat-count check sensitive to cross-ratio.** Every projective line skew to both axes is the graph of an invertible \(T:U\to V\). It contains exactly \(\lvert A\cap\bar T^{-1}(B)\rvert\) retained points, where \(\bar T\) is its projectivity. Each projectivity gives \(q-1\) distinct graph lines. Count a graph line as a rank-two flat only when it has at least two retained points. This independently checks the part of the line histogram most likely to distinguish the two size-four orbits.

The higher-rank lift is an iterated projective cone with the new apex deleted at each step. For a parent with kernel intersection \(D\) of dimension \(d\), choose the child kernel \(E\le D\) of dimension \(e\). The lifts of a fixed nonzero \(W'\) are then parametrized by maps \(W'\to D/E\), giving exactly \({d\brack e}_q q^{(d-e)\dim W'}\). This argument does **not** extend to \(W'=0\): no kernel point was retained, so there is just the bottom flat.

### H2 — Erecting a truncation by exact cover

The direct sources are Crapo, *Erecting Geometries* (1970), and Knuth, *Random Matroids* (1975). Write \(n=r(N)\). Crapo’s criterion says that the copoints of a nontrivial erection are proper spanning blocks, each \((n-1)\)-closed in \(N\), such that every basis of \(N\) lies in exactly one block. This is precisely an exact-cover matrix with **bases as rows and admissible blocks as columns**. Knuth’s *Dancing Links* (2000) is an enumeration method for that matrix. A useful known solution for every proposed seed is the rank-\(r\) truncation of the original direct sum: its hyperplanes must pass the cover constraints *before* any polynomial cuts are imposed.

Using the hyperplane-contribution identity in the question, there is no need for floating-point optimization. If a rejected cover has coefficients \(a_0,b_0,c_0\) with \(c_0>0\), the exact integer cut on the next cover’s coefficients is
\[
4c_0^2a-2b_0c_0b+b_0^2c\ \ge 1.
\]
The left side is \(4c_0^2\Gamma(-b_0/(2c_0))\). For the rejected cover it equals \(-c_0(b_0^2-4a_0c_0)\le0\); for every quadratic with \(c>0\) and negative discriminant it is a strictly positive integer. Thus even a **zero**-discriminant cover is safely removed. For symmetry reduction, \(\mathrm{GL}(3,2)\times S_m\times S_k\) acts on the seed. Use it to identify equivalent branches, not to require an invariant cover: that latter shortcut could discard the desired erection.

### H3 — Mixed-field projective 2-sums

Brylawski’s *Modular Constructions for Combinatorial Geometries* (1975) gives the parallel-connection framework; Oxley’s *Matroid Theory* (2nd ed., 2011) is a reference for the 2-sum. Connect at \(p\), then delete \(p\). This is an abstract matroid operation and needs no common field. For component spans \(S_1,S_2\) of the selected points, its rank is
\[
\dim S_1+\dim S_2-\mathbf1_{p\in S_1}\mathbf1_{p\in S_2}.
\]
This also explains the exceptional flat pairs. If only \(S_1\) contains \(p\), closure on side 2 fills \(\langle S_2,p\rangle\) apart from the deleted point. That adds a point whenever \(S_2\ne0\), but none when \(S_2=0\). The span \(p\) alone is never generated on either side.

For a component over \(\mathbb F_s\), the complete incidence table for an \(i\)-dimensional child in a fixed \(j\)-dimensional parent is:

| Parent | Child avoids \(p\) | Child contains \(p\) |
|---|---:|---:|
| Avoids \(p\) | \({j\brack i}_s\) | \(0\) |
| Contains \(p\) | \(s^i{j-1\brack i}_s\) | \({j-1\brack i-1}_s\) |

Take out-of-range entries as zero and discard the child equal to \(p\). Multiply the two component entries and retain only admissible child pairs. The Gaussian coefficients are polynomials in \(s\), so this computes flag counts in \(\mathbb Z[Q]\) directly, without interpolation from sampled field sizes.

For the final sign step, Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry* (2nd ed., 2006), is a reference for exact Sturm and subresultant methods. Isolate roots of the **leading cubic coefficient as well as the discriminant** on \([2,\infty)\): at a degree drop, test the specialized lower-degree polynomial itself. A negative interval is a matroid result only if it contains a prime power; conversely, nonnegative cubic discriminant certifies reality, with nonpositivity of the roots following when the specialized \(\Gamma\)-coefficients are nonnegative. I don’t know a published evaluation of this mixed-field family, or a published maximum for the H1 grid.
