REPORT:
**Downward failure at \((5,7)\) is ruled out.** The SAT search found a colouring on 26 vertices with no red \(\mathrm{MC}_5\) and no blue \(\mathrm{AP}_7\). Thus \(R_{\mathrm{ord}}(\mathrm{MC}_5,\mathrm{AP}_7)\ge 27\), consistent with the conjectured value of 27. This does not distinguish equality from upward failure.

**Witness:** On vertices \(1,\ldots,26\), read the following bits in lexicographic order of pairs \((i,j)\), \(i<j\), with `1` red and `0` blue.

```text
0000011111011111111111010000000011111111111111111000111111111111111110100000001110111111111111000010110111111111111111111111111111110100001001111111111111001001111111111111010010111111111110000101011111111000000101111111001010111111110101011111111000101111111000000111110001011111000000111000001010010111000101001010000000000
```

**Exact certificate:** Among all 65,780 increasing five-tuples \(a<b<c<d<e\), **0** had \(ab,bc,cd,de,ea\) all red. Among all 657,800 increasing seven-tuples \(a<b<c<d<e<f<g\), **0** had \(ag,gb,bf,fc,ce,ed\) all blue. These direct counts certify the lower bound independently of the 23-vertex forcing result.

The colouring also contains exactly **59** reflected blue \(\mathrm{AP}_6\) copies. Each starts at its greatest vertex and then visits that vertex’s globally earliest blue predecessor. Across all 2,600 deleted triples, the number of surviving copies ranged from **4 to 52**. The witness therefore satisfies every deletion constraint without forcing either forbidden graph.
