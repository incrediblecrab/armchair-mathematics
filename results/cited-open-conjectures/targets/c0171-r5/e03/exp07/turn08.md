REPORT:

No counterexample. Both proposed label templates satisfy \(R\ge\mathrm{rad}\), apart from the excluded even-order paths. The bounds allow arbitrary finite label multiplicities and selective edges, so optimizing the degree vector or parent choices further within these templates cannot produce a violation. This supports the statement but does not prove it for arbitrary graphs.

**Three-tip template.** For every \(a\ge1\), the radius is exactly \(3a\): each vertex has a tip-label coordinate at least \(3a\), admissible edges change it by at most one, and the mandatory tree reaches every vertex from \(0\) within \(3a\) steps. The computed lower bounds on \(2R-6a\), with common denominator \(419430400\), were:

| \(a\) | Certified lower-bound numerator |
|---|---:|
| 1 | 56,061,408 |
| 2 | 373,802,140 |
| 3 | 742,966,348 |
| \(a\ge4\) | \(1,107,820,636+364,854,288(a-4)\) |

These are lower bounds, not claimed optima. To obtain them, peel copies of degree at most four, which cannot increase \(R\). At a skeleton site with \(c\) surviving copies and \(z\) other copies within two sites, its directed contribution to \(2R\) is at least \((\sqrt t+c\sqrt5)/\sqrt{m+c+z}\), where \(t\) is its mandatory original degree and \(m\) the largest skeleton degree in its closed neighborhood. Transferring \(\tfrac4{25}(\sqrt{1+c}-1)\) to each other site within distance two preserves the total. Integer square-root bounds certify the resulting site minima, with analytic bounds for \(c\ge256\) or \(z\ge65536\). From \(a=4\) onward, increasing \(a\) adds exactly nine ordinary degree-two sites without changing the exceptional site counts. This gives the last row without a size or degree cutoff.

**Cube-prefix template.** The radius is exactly \(d\): a complementary label witnesses distance at least \(d\) at every vertex, and upward parents reach the unique top in at most \(d\) steps. Two cases exhaust the label supports.

- **Some proper rank has just two labels.** By complementation take that rank \(k\le d/2\). Its two labels are disjoint: they are the first \(k\) and last \(k\) coordinates of a saturated chain. Nesting then separates the proper labels into two channels, with no admissible edge crossing between them. Upward paths protect one representative at each site of the resulting \(2d\)-site cycle, forming a \(P_{2d}\). After peeling unprotected vertices of degree at most four, any surviving extras contribute a certified total gain greater than \(3/5\) in the directed sum \(2R\), against an endpoint penalty of at most \(2-\sqrt2<3/5\). If none survive, the remainder is \(C_{2d}\) or \(P_{2d}\). The cycle gives equality. For the path, the first restoration adding an edge increases \(R\) by at least \(1-\sqrt3/2>3/2-\sqrt2\), more than the path deficit. Only the unrestored even path can violate the inequality.
- **Every proper rank has at least three labels.** Reserve three distinct representatives per internal rank and one at each endpoint. The exact edge identity \(1/\sqrt{ab}=(1/a+1/b)\sqrt{ab}/(a+b)\) gives a local lower bound using the maximum possible endpoint degree. Summing the certified rank bounds gives \(R-d\) at least \(2526550480,\ 1485497975,\ 661013850\), respectively, divided by \(10^{10}\) for \(d=3,4,5\). For all \(d\ge6\), the bound is \((105471276d-513857650)/10^{10}>0\): each additional dimension adds one ordinary internal rank. Dimension one has radius one and \(R\ge1\).

As a direct optimization check, in dimension six with one adjacent transposition and one duplicated nontop label, exhaustive enumeration found 253 admissible labeled edge selections of cycle rank at least five. Their **exact minimum** gap was \(\sqrt6+5/\sqrt3-49/12>0\), attained with degree products \(3,4,6,9,12,16\) of multiplicities \(2,2,6,2,6,1\).
