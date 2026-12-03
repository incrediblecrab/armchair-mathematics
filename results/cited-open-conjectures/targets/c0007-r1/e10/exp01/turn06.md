REPORT:

**The gluing hypothesis is confirmed: there is an 18-vertex avoider.** It proves \(R_{\mathrm{ord}}(K_4,\mathrm{AP}_6)\ge 19\), not a counterexample to Conjecture 4.22. Combined with the research log’s certified exclusion on 19 vertices, this gives \(R_{\mathrm{ord}}(K_4,\mathrm{AP}_6)=19=F(4,6)\).

**Reproducible witness.** Order the vertices \(0<1<\cdots<17\). Number the pairs \((i,j)\), \(i<j\), lexicographically starting at bit zero. Colour a pair red exactly when its bit is set in `0x835a69bfbeb7f7cef95befa36ff036fb1f1b0`; all other pairs are blue. Direct enumeration found **0 red \(K_4\)** among all 3,060 four-sets and **0 blue \(\mathrm{AP}_6\)** among all 18,564 six-sets. For each \(a<b<c<d<e<f\), the blue test used exactly \(af,bf,be,ce,cd\), with no restriction on the other edges.

The red-adjacent anchors are \(x=5\) and \(y=14\), with blue degrees 5 and 7. Their closed red neighbourhoods cover all 18 vertices: the common red neighbours are the blue clique \(\{0,1,4,7\}\), and no vertex is blue to both anchors. With the crossing colours fixed as in the witness, **28 of 90** interleavings preserving both neighbourhood orders avoid both forbidden graphs.

The local enumeration found 3,606,865, 288,512 and 301 ordered triangle-free-red, blue-\(\mathrm{AP}_6\)-free masks on 10, 11 and 12 vertices, respectively. Of all 16,027,648 one-vertex extensions of the 12-vertex masks, 483,821 remained red-triangle-free and none also avoided blue \(\mathrm{AP}_6\). Thus the minimum-blue-degree reduction holds, but excluding 18-vertex avoiders by this gluing is impossible.
