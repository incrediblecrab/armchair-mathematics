REPORT:

The downward hypothesis is **ruled out**: an explicit colouring of \([25]\) avoids both a red \(\mathrm{MC}_7\) and a blue \(\mathrm{AP}_5\). Thus \(R_{\mathrm{ord}}(\mathrm{MC}_7,\mathrm{AP}_5)\ge 26\). This is not a counterexample to the conjectured value \(26\); equality remains undecided by this test.

**Colouring.** Partition \([24]\) into six consecutive blocks \(B_i=\{4i-3,4i-2,4i-1,4i\}\). Colour all edges within each block blue. For \(i=1,\ldots,5\), colour the edges from \(s_i\) to the three smallest vertices of \(B_{i+1}\) blue, where \((s_1,\ldots,s_5)=(2,8,12,16,20)\). Colour the edges from \(25\) to \(1,3,4,24\) blue. All other edges are red.

**Exact certificate.** The unrestricted row-threshold SAT run returned this colouring with no assumptions and zero conflicts. It has **55 blue and 245 red edges**. Independent enumeration found **0 red \(\mathrm{MC}_7\)** among all 480,700 seven-sets, checking the six consecutive edges and the closing edge; and **0 blue \(\mathrm{AP}_5\)** among all 53,130 five-sets \(a<b<c<d<e\), checking \(ae,eb,bd,dc\).
