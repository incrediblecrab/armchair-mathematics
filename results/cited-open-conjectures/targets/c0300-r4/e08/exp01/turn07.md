REPORT:

**All 231,915,894 reduced noncubic order-26 candidates passed.** For one designated degree-two vertex \(x\) in each graph, the exact maximum of \(p=\Pr(u,v\in I)\) over core distributions with every marginal exactly \(3/8\) was either \(1/4\) or \(3/8\). Thus \(x\) was available with probability at least \(1/4+p=1/2\), exceeding the required \(3/8\) by at least \(1/8\).

| Degree-two vertices | Cubic kernels enumerated | Candidates | Maximum \(p=1/4\) | Maximum \(p=3/8\) |
|---:|---:|---:|---:|---:|
| 2 | 339,722 | 3,734,750 | 1,340,221 | 2,394,529 |
| 4 | 49,566 | 72,631,577 | 24,233,930 | 48,397,647 |
| 6 | 7,595 | 139,449,160 | 42,022,849 | 97,426,311 |
| 8 | 1,249 | 16,085,040 | 4,283,371 | 11,801,669 |
| 10 | 233 | 15,367 | 4,182 | 11,185 |
| 12 | 50 | 0 | 0 | 0 |
| **Total** | **398,415** | **231,915,894** | **71,884,553** | **160,031,341** |

The enumeration used dual spherical triangulations, assigned zero, one, or two subdivisions per edge up to kernel automorphism, and enforced triangle-freeness and the cofacial distance constraint. Passes were certified by rational independent-set distributions, not by solver tolerances. The marginal of \(u\) always gives \(p\le3/8\). A three-edge core path \(u-a-b-v\) gives the sharper \(p\le1/4\): joint selection of \(u,v\) excludes both \(a,b\), while the disjoint events of selecting \(a\) or \(b\) have total probability \(3/4\).

**Rebuildable example attaining the smaller optimum.** Take two 12-cycles \(a_i,b_i\), with indices modulo 12. Add rungs \(a_i b_i\), subdividing the rungs at \(i=0,6\) once each. Assign the following palettes; choose a label uniformly from \(0,\ldots,7\) and select every vertex carrying it.

| Vertices | Palette |
|---|---|
| \(a_i\), even \(i\) | \(\{0,1,2\}\) |
| \(a_i\), odd \(i\) | \(\{3,4,5\}\) |
| \(b_i\), odd \(i\) | \(\{0,6,7\}\) |
| \(b_i\), even \(i\notin\{0,6\}\) | \(\{3,4,5\}\) |
| \(b_0,b_6\) | \(\{1,2,3\}\) |
| Both subdivision vertices | \(\{4,5,6\}\) |

Adjacent palettes are disjoint, and every vertex has marginal exactly \(3/8\). Delete the subdivision vertex on rung zero: its neighbors share labels \(1,2\), giving \(p=2/8\). The path \(a_0-a_1-b_1-b_0\) proves this is optimal.

**No counterexample was found.** This verifies the stated extension hypothesis for the enumerated order-26 class. It supports the conjecture \(\chi_f(G)\le8/3\), but does not prove it at larger orders; the quoted independence bound is the theorem, not the conjecture.
