REPORT:

No counterexample exists in the tested family. All **158,428** nonisomorphic 30-vertex duals of simple 4-connected plane triangulations on 17 vertices admit eight independent sets covering every vertex exactly three times. Choosing one of the eight sets uniformly gives every vertex inclusion probability exactly \(3/8\), so \(\chi_f(G)\le 8/3\).

The census used vertex splitting from the octahedron and deduplication by canonical rooted-map codes. Its **27,930,828** root-flag orbits at order 17 matched an independent count from Tutte’s triangulation formula. For every dual, a separate verifier checked that each vertex mask had exactly three bits and that adjacent masks were disjoint. No graph was filtered by \(\alpha(G)\), and none required an LP fallback.

For **158,287** classes, the certificates also imply \(\chi_f(G)\le 5/2\) via a homomorphism to \(C_5\) or the Petersen graph. For the remaining **141**, the verified bound is \(8/3\), not necessarily tight. The eight-set certificates rule out every proposed weighting with \(8A<3W\): the average weight of the eight sets is exactly \(3W/8\). This closes the order-30 hypothesis and supports, but does not prove, the general fractional conjecture.
