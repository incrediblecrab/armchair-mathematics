I know of no pre-paper counterexample and have no basis for calling the statement false. **Two candidates can be ruled out exactly:** the three-copy gadget rooted on a subdivided Petersen edge, and every \(k=5\) triangle–pentagon construction. The certificates below are direct deductions, not claims attributed to the cited literature.

**1. Rooted cubic fragments.** Meringer’s `genreg` is a classical source for the small connected cubic graphs; McKay’s `nauty` can reduce the edges to automorphism orbits. Isaacs’s dot product is a source of further Petersen-based fragments beyond the two Blanuša snarks. A useful screening rule is that if a base colouring gives either endpoint of an edge a high colour, it extends over subdivision: the root takes a 1-colour absent from its neighbours, and no old distance decreases.

Even though Petersen itself is uncolourable, its subdivided edge passes the pinned test. Label its outer cycle \(a_i a_{i+1}\), inner cycle \(b_i b_{i+2}\), and spokes \(a_i b_i\), with indices modulo five. Subdivide \(a_0b_0\) at \(x\). In order \(1_a,1_b,2,3\), a colouring is
\[
\{x,a_1,a_3,b_4\},\quad
\{a_2,a_4,b_0,b_1\},\quad
\{a_0,b_2\},\quad
\{b_3\}.
\]
The first two sets are independent and \(d(a_0,b_2)=3\). Petersen is edge-transitive, so this rules out every choice of its edge.

**2. Cyclic Petersen covers.** Gross and Tucker’s *Topological Graph Theory* gives the voltage-graph techniques for this search. For \(p=3\), negating all six shifts just relabels sheet \(i\) as \(-i\), reducing 728 vectors to 364 before using any base automorphisms. Watkins’s generalized Petersen graphs give named test cases: \(G(5p,r)\), with outer step one and inner step \(r\equiv\pm2\pmod5\), covers Petersen by reducing indices modulo five. In particular, \(G(10,3)\) is a positive control using only the two 1-colours: put even outer and odd inner vertices in one class, and the rest in the other. For the negative control, Petersen has diameter two, so each high class has size at most one. Any two vertices can be moved onto its outer pentagon by symmetry (in the two-subset model, pairs are classified by whether they intersect), leaving the inner pentagon untouched.

**3. Triangle–pentagon cells.** Fisher’s triangle decoration is the classical cubic analogue. Reed, Smith and Vetta’s work on odd-cycle transversals gives the relevant deletion viewpoint, with the extra requirement here that packing distances be checked in the original graph.

For \(k=5\), the five triangle cells form a ring, and each has one port linked to the sole pentagon. **Give those five triangle ports colour 2.** No two are adjacent or have a common neighbour: their triangle neighbours lie in distinct cells and their pentagon neighbours are distinct ports. Give any one pentagon vertex colour 3. What remains is exactly a 10-cycle through the triangles and a four-vertex path in the pentagon, both bipartite. This certificate works for all twelve pentagon port orders, leaving only \(k=3,4\) for the proposed cell search.
