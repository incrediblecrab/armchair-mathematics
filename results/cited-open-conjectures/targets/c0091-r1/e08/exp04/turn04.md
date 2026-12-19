REPORT:
**The substitution hypothesis is ruled out.** On both the order-10 triangle–square obstruction and the order-14 graph \(H\), substituting at *any one vertex* already restores a proper 2-homogeneous colouring with at most four colours. No mask restores unrestricted feasibility without also restoring four-feasibility.

| Base | Empty mask | Nonempty masks with checked four-colouring | Maximum order |
|---|---|---:|---:|
| Triangle–square | No loopless quotient | 1,023 of 1,023 | 130 |
| \(H\) | No loopless quotient | 16,383 of 16,383 | 182 |

The triangle–square base has triangles \((0,1,2)\), \((5,8,9)\), square \((3,6,4,7)\), and joining edges \(03,14,25,68,79\). \(H\) is the subdivided-\(K_4\) pentagon closure from the research log.

For all **17,406 nonempty masks**, a colouring was constructed on the expanded graph and checked at every vertex \(v\): \(c(v)\notin c(N(v))\) and \(|c(N(v))|=2\). SAT supplied the singleton witnesses; the monochromatic-port extension supplied larger masks, including adjacent substitutions. For each empty mask, the equal-neighbour-pair search found no loopless quotient. An independent exhaustive enumeration up to colour renaming also found zero complete colourings: the counts at the last two depths were \(4,0\) for the triangle–square base and \(61,0\) for \(H\).

The other two four-infeasible connected cubic bases of order 10 gave the same result: each empty mask was unrestricted-infeasible, and all 1,023 nonempty masks per base had checked four-colourings. This excludes the proposed family, not a counterexample to Question 4.1 in general.
