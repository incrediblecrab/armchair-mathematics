REPORT:

None of the three \(\mathrm{Co}_1\) actions is a counterexample. In fact, **1,472,886,296,323,031,040 elements derange all three orbits simultaneously**. That is more than one third of \(|\mathrm{Co}_1|=4,157,776,806,543,360,000\), already enough to exceed \(89/325\) on each orbit.

| Orbit size | Point stabilizer | Exact derangement count \(D\) | Exact \(\delta=D/|\mathrm{Co}_1|\) |
|---:|:---|---:|---:|
| 98,280 | \(\mathrm{Co}_2\) | 2,144,998,530,389,826,240 | \(97146672572003/188305108992000\) |
| 8,386,560 | \(\mathrm{Co}_3\) | 2,393,330,035,327,851,840 | \(9853960949143/17118646272000\) |
| 8,292,375 | \(2^{11}\!:\!M_{24}\) | 2,340,281,638,782,500,864 | \(4410803344/7836294375\) |

**Counting certificate.** For each tested matrix, enumerating \(\ker(g-I)\) on \(\Lambda/2\Lambda\) gave the fixed-point counts \((a,b,c)\) on the three orbits, with \(c\) counting fixed frames. Enumeration in the frame stabilizer gave 35 distinct triples. For \(c>0\), double-counting pairs of an element and a frame it fixes gives the proportion of the full group with that triple: it is the proportion in the stabilizer **divided by \(c\)**.

For \(c=0\), 16 distinct conjugacy classes with \(a+b>0\) were counted using their exact centralizer orders. Completeness did not depend on finding every class by search: the counted elements already contributed exactly \(|\mathrm{Co}_1|\) to **each** of \(\sum_g a(g)\), \(\sum_g b(g)\), and \(\sum_g c(g)\). By transitivity these are the full sums, so every remaining element has triple \((0,0,0)\).

The smallest proportion is about \(0.516\), on the \(\mathrm{Co}_2\) orbit. The orbit distinction matters, but this hypothesis is ruled out; it does not settle the universal inequality.
