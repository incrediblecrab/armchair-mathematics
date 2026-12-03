REPORT:

**No counterexample found.** An explicit colouring proves \(R_{\mathrm{ord}}(\mathrm{MC}_4,\mathrm{AP}_9)\ge 28\), matching the conjectured lower bound. Thus the formula cannot fail downward at \((4,9)\). The search excluded the entire \(p=\mathrm{none}\) branch on 28 vertices, but none of the 21 finite branches \(p=8,\ldots,28\) was resolved for unrestricted suffixes.

**27-vertex certificate.** For \(i<j\), colour \(ij\) red iff bit \(j-i-1\) of hexadecimal row \(i\) is set, least significant bit first; otherwise colour it blue.

```text
1253f80 1efe000 69efe0 7ffe80 1a7ff8 1fff80 fffc0 34fff 3fec0 1ffe0 fff0 7f00 3fb0 1fc0 fe0 4b0 258 12c 96 4b 0 0 0 0 0 0 0
```

There are 194 red edges. Direct enumeration found **0 red \(\mathrm{MC}_4\)** on all 17,550 four-sets and **0 blue \(\mathrm{AP}_9\)** on all 4,686,825 nine-sets, using the path order \(x_1,x_9,x_2,x_8,x_3,x_7,x_4,x_6,x_5\) for \(x_1<\cdots<x_9\). The suffix has \(H_6=\{8,\ldots,27\}\), \(H_8=\{18,20,26\}\), and least hit \(p=8\).

**What was excluded on 28 vertices.** For \(p=\mathrm{none}\), the red suffix neighbourhoods of 1 and 2 can be reduced to \(H_8\) and \(H_6\), respectively, without changing any suffix edge. The possible sizes satisfy \(9\le |H_6|\le16\): the red neighbourhood of 2 splits into two blue cliques of size at most eight, while any 18 suffix vertices outside \(H_6\) would require at least 63 blue edges by the same clique split (now of size at most five), but permit at most 62 by alternating peeling. Seven SAT refutations covered this range with all 325 suffix edges unrestricted; independent reverse-unit-propagation checks reached the empty clause in all seven.

Across **all** \(p\), a separate checked refutation excluded all 84 ways to partition the 26-vertex suffix into four consecutive blue cliques. Another excluded agreement within four edge changes between any ordered 25-subset of that suffix and any ordered 25-subset of the displayed witness, covering all 9,126 placement pairs.

The evidence supports 28 but does not establish equality. A counterexample at this pair would need a finite least hit and a suffix requiring at least five consecutive blue-clique intervals; the unrestricted finite-branch searches returned **UNKNOWN**, not UNSAT.
