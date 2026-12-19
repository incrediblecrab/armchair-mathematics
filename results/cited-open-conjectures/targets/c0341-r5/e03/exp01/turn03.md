REPORT:

**No counterexample exists among subdivisions of the triangular prism, cube, or octahedron for \(k=2,3\).** Every subdivision meeting the odd-girth threshold admits an actual \((2k+1:k)\)-coloring, not just a fractional coloring of that ratio. The overlap-incompatibility hypothesis is ruled out for these cores; the general conjecture remains unresolved.

The exact search covered **47,485** coordinatewise minimal length vectors up to core automorphism:

| Core | \(k=2\): minimal vectors | Without a \(C_5\) map | \(k=3\): minimal vectors | Without a \(C_7\) map |
|---|---:|---:|---:|---:|
| Triangular prism | 482 | 0 | 2,098 | 10 |
| Cube | 992 | 0 | 9,043 | 92 |
| Octahedron | 4,906 | 0 | 29,964 | 754 |

For each edge-parity pattern, I imposed the odd-girth threshold on every simple core cycle of odd total length. For every minimal solution, the search found \(k\)-element branch sets in a palette of \(2k+1\) and checked each endpoint overlap \(c\) in integer arithmetic: \(k-c\le s\) for length \(2s\), and \(c\le s\) for length \(2s+1\). These checks certify that each path extends, and its interior is disjoint from all other path interiors. Counting the palette colors with each branch-membership pattern \(S\) gives the requested masses \(x_S\), all integral. Increasing a path length by two preserves its coloring by inserting a two-edge backtrack, so the certificates cover all nonminimal vectors too.

The **856 failures to map to \(C_7\)** are genuine but are not fractional obstructions. A smallest example is the prism with edge order \(01,02,03,12,14,25,34,35,45\) and respective path lengths \(3,3,3,3,2,2,1,1,2\). It has 17 vertices, odd girth 9, and exact \(\chi_f=16/7<7/3\), verified by matching rational primal and dual certificates on the expanded graph. Weight every vertex 1 except the internal vertex on path \(45\), which gets 0. Then \(W=16\) and the maximum independent-set weight is \(A=7\): the certificate margin is \(3W-7A=-1\), not positive.
