REPORT:
No counterexample was found. The specified 14-gon exchange adds **1,386** outsiders but loses **53,551** star members. Exact computation also rules out positive gain for every compatible orbit union in the two finite searches and for every inflation parameter \(k\ge3\) in the four-packet decagon search.

| Polygon and packet domain | Outsiders \(x\) | Star loss \(y\) | Gain \(x-y\) | Family size |
|---|---:|---:|---:|---:|
| \(n=14\), specified \(+2\) orbit | 1,386 | 53,551 | −52,165 | 6,621 |
| \(n=14\), best nonempty compatible union of \(+2\) orbits, packets of at most 5 chords | 504 | 14,253 | −13,749 | 45,037 |
| \(n=15\), best compatible union adding outsiders, \(+5\) orbits of 2–4 chords of length 2 or 3 | 3,432 | 55,626 | −52,194 | 155,818 |
| Inflated decagon, \(k=3\) (\(n=13\)), best four packets with no common chord | 3,432 | 8,502 | −5,070 | 11,726 |

The finite maxima are attained by single orbits: at \(n=14\) use seed \(\{(0,2),(2,4),(4,6),(8,10),(10,12)\}\); at \(n=15\) use \(\{(2,4),(5,7),(7,9),(10,12)\}\). Counts used unions of triangulation bitsets, so overlapping completions and repeated star losses were counted only once.

**The inflation result covers all \(k\ge3\), not just sampled values.** Restricting a triangulation to decagon chords leaves one face against \((9,0)\), with \(r\) old vertices. Every profile in the same \(r\)-layer has the same completion multiplicity. Searching the 2,310 noncrossing two- or three-chord packets gave nonpositive gain in every layer \(r=3,\ldots,10\) for any compatible choice of at most four packets. For exactly four distinct packets with no common chord, the \(r=3\) maximum was \(-117\). Each such profile has \(C_{k+1}\) completions, so **every admissible exchange satisfies \(x-y\le-117C_{k+1}<0\)**.

For a reproducible \(k=3\) maximizer, put \(e=(0,2), a=(5,7), b=(7,9), c=(0,3)\) and take packets \(\{a,b\},\{e,b\},\{e,a\},\{e,a,c\}\). Its exact gain for every \(k\ge3\) is
\[
3C_{k+6}-2C_{k+5}-C_{k+7}
=-\frac{6(k^2+10k+26)}{(k+7)(k+8)}C_{k+5}.
\]
These packet domains are therefore ruled out as sources of a counterexample; the unrestricted conjecture remains unresolved.
