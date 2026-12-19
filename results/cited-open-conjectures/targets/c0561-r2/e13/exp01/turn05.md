REPORT:

**No counterexample exists among families invariant under permutations within five labeled triples.** At \((n,d)=(15,6)\), their exact maximum is \(\binom{15}{6}=5005\). No symmetry between triples was imposed, and no search roots remain unresolved.

The decisive restriction came from the central profiles \(x\in\{1,2\}^5\). If the selected vectors \(x-1\) realize all four binary patterns on coordinates \(i,j\), the family shatters a seven-set: probe two points in each of triples \(i,j\) and one in each other triple. On a two-point probe, count 1 permits the empty trace, count 2 permits the full trace, and either permits each singleton. On a one-point probe, either count permits both traces. This was also checked directly using labeled intersections.

Of **7,581** central antichains, **1,700** passed this necessary test, forming 35 orbits under block relabeling and global complementation. For each orbit, I fixed its central profiles and computed the maximum antichain weight on the remaining compatible profiles, using weight \(\prod_i\binom{3}{x_i}\). An integer chain cover and a matching-weight antichain certified each width. For central sizes \(0,1,2,3,4,5\), the largest widths were respectively **4005, 4248, 4491, 4734, 4977, 5005**. Only the five binary unit vectors and their complements reached the last bound.

The complete sixth layer attains 5005: it is Sperner, shatters \([6]\), and misses the full trace on every seven-set. Thus the five-triple counterexample search is exhausted; the unrestricted conjecture is not settled by this computation.
