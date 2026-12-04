REPORT:
The downward-failure hypothesis is false: an explicit colouring of \(K_{27}^{<}\) avoids both targets, so \(R_{\mathrm{ord}}(\mathrm{MC}_6,\mathrm{AP}_6)\ge 28\). This matches the conjectured lower bound; it does not prove equality.

To rebuild the colouring, list the pairs \((i,j)\), \(1\le i<j\le27\), in lexicographic order starting at bit 0. Colour a pair red if its bit is 1 and blue otherwise, reading from the least significant bit of this mask:

`0x154e3c507c7f0fc1fe1ff0ffc3ff87ff87ffc3fff8fffc1fffe1ffff05ffffd7ffff7fffe82ffffe3ffff40`

**Exact certificate:** For all \(\binom{27}{6}=296{,}010\) tuples \(a<b<c<d<e<f\), direct enumeration found **0** with \(ab,bc,cd,de,ef,af\) all red and **0** with \(af,bf,be,ce,cd\) all blue.

The disjoint-pentagon SAT case returned this colouring with red pentagons \((1,8,14,19,25)\) and \((2,6,11,16,22)\). Thus even two disjoint red pentagons do not force a target on 27 vertices. The overlapping-witness case timed out after 80 seconds; no conclusion from that case is needed.
