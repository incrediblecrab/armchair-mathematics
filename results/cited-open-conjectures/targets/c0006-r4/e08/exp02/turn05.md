REPORT:

The proposed downward failure at \((3,14)\) is ruled out: an explicit colouring of 32 vertices avoids both a red triangle and a blue \(\mathrm{AP}_{14}\). Thus \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{14})\ge 33\), matching the conjectured lower bound. This does not prove equality.

To rebuild the colouring, label vertices \(1,\ldots,32\) in order by the digits of `03030330300301111111422424424242`. Colour an edge red exactly when its endpoint labels differ by \(1\) or \(-1\) modulo 5; colour it blue otherwise. This is the degree-13 case, with 205 red edges.

**Exact certificate:** Direct enumeration found 0 red triangles among all 4,960 triples. Of all 471,435,600 increasing 14-tuples, exactly 8 had their first 12 traversal edges blue in the paper’s left-first order. All 8 had a red final edge, so the blue \(\mathrm{AP}_{14}\) count is 0.
