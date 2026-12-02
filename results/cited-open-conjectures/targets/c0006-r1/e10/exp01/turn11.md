REPORT:

**\(R_{\mathrm{ord}}(\mathrm{MC}_5,\mathrm{AP}_7)=27\).** An avoiding colouring exists on 26 vertices, and none exists on 27. This confirms Conjecture 4.13 at \((5,7)\), where the predicted value is \(\lceil(5-\tfrac12)(7-1)\rceil=27\). It does not settle the general conjecture.

**Lower certificate.** Direct enumeration of the 26-vertex colouring in the research log found **0 red cycles among 65,780 five-subsets** and **0 blue alternating paths among 657,800 seven-subsets**.

**Upper certificate.** All 351 edge colours on 27 vertices were free. The encoding joined the two blue wings at \(f\): their witnesses satisfy \(a<b<c<d<e<f<g\), so they combine into exactly the traversal \(a,g,b,f,c,e,d\). For red, two increasing two-edge paths meeting at their middle vertex, together with the closing edge, give exactly a monotone five-cycle.

The degree constraints used to finish the search exclude no avoider. In clockwise order after any vertex \(v\), a red path on four red neighbours would close through \(v\). Ranking those neighbours by longest increasing red path therefore partitions them into three blue cliques of size at most six. Thus every vertex has blue degree at least eight. Conversely, rank each blue edge by the longest outside-in alternating prefix ending there, measured in edges. Its rank \(t\) is at most five. At odd rank the high endpoint is unique among edges of that rank; at even rank the low endpoint is unique, since otherwise the outer edge’s prefix extends to the inner edge. Only \(27-t\) such endpoints have room for the prefix. Hence there are at most \(\sum_{t=1}^5(27-t)=120\) blue edges, forcing at least three vertices of blue degree exactly eight.

The resulting unrestricted CNF had **24,384 variables and 124,581 clauses**. Independent reverse unit propagation verified **2,279,479 proof additions through the empty clause**, not merely the solver’s UNSAT verdict. The DIMACS SHA-256 was `df03fa4fad50e4fe77327bbe4d14bad583b37a6c509fce86cad498ac1edb02d1`; the additions through the empty clause hashed to `e3d5380eeb19edf9b3c84ae7f0191d5f720c7244874a268f807c958f602127d5`.

The closest 27-vertex colouring had **zero red cycles and exactly one blue path**, with traversal \((17,26,19,24,21,23,22)\). The refutation proves that one forbidden copy is optimal: this parameter pair cannot supply a counterexample.
